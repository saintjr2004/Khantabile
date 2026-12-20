# Khantabile by jay_ts
# Editor Functions

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog
from pathlib import Path
import heapq
from bisect import bisect_left, bisect_right
import json
import re
import math
import struct
import os
import time
import tempfile

from core import Sequence, ctrl_segments, CTRL_LIMITS, CTRL_DEFAULTS, NAMES, copy_note_controls
from instruments import CATALOG, name as inst_name, sections as inst_sections
from romtool import Rom, MUSIC_IDS, check_sequence, CLEAN_CLONE_SHA
from safety import validate, synchronize
from tuning import fix_sf2
from soundfont import read_hftf_soundfont, InvalidHFTFSoundFont
from tracks import MAX_TRACKS, arrange_tracks
from midi_import import read_midi
from midi_dialog import MidiImportDialog
from structure import (
	layout as song_layout,
	restructure,
	tempo as song_tempo,
	change_tempo,
	MAX_TICKS,
	rest as encode_rest,
	BPM_FACTOR,
)
from transport import (
	TempoMap,
	tempo_events,
	loop_bounds,
	mix_events,
	mix_at,
	apply_mix,
	PitchMap,
	apply_pitch,
	VIB_DEPTH_TABLE,
	LFO_RATE_TABLE,
)

# paths relative to the project root
PROJECT_DIR = Path(__file__).resolve().parent.parent
SAVE_DIR = PROJECT_DIR / "save"
SONGS_DIR = PROJECT_DIR / "songs"
SEQ_TYPES = [('Raw CPS-3 Sequence (.seq)', '*.seq')]
MIDI_TYPES = [('MIDI files', '*.mid *.midi'), ('All files', '*.*')]
DIALOG_DEFAULTS = {
	'load_rom': PROJECT_DIR,
	'load_soundfont': PROJECT_DIR,
	'load_sequence': SONGS_DIR,
	'import_midi': SONGS_DIR,
	'save_sequence': SONGS_DIR,
	'export_rom': PROJECT_DIR,
	'export_donor': PROJECT_DIR,
}

# keep the DLL handle alive on windows
_dll_handle = None
if os.name == 'nt':
	dll_dir = os.environ.get('HFTF_FLUIDSYNTH_DIR', r'C:\FluidSynth\bin')
	if os.path.isdir(dll_dir):
		os.environ['PATH'] = dll_dir + os.pathsep + os.environ.get('PATH', '')
		_dll_handle = os.add_dll_directory(dll_dir)

def preview_end(seq, track):
	tick, event = seq.timeline(track)[1][-1]
	return None if event.raw[0] == 0xff else tick

def preview_ends(seq):
	ends = {t: preview_end(seq, t) for t in seq.pointers}
	bounds = {t: loop_bounds(seq.timeline(t)[1]) for t in seq.pointers}
	horizon = max([v for v in ends.values() if v is not None] + [0])
	longest = max((b[1] - b[0] for b in bounds.values() if b), default=0)
	
	# repeat short loops cuz otherwise it won't preview
	return {t: (v if v is None or not bounds[t] or bounds[t][1] - bounds[t][0] == longest else
				horizon)
			for t, v in ends.items()}

def display_width(duration, scale=1.3):
	return max(8, duration * scale) if duration <= 1 else duration * scale

def drag_pitch(raw, delta, pitches):
	# clamp raw pitch and all transposed copies
	low = max(-raw, -min(pitches))
	high = min(127 - raw, 127 - max(pitches))
	return raw + max(low, min(high, delta))

NOTE_STEPS = {
	'1/1': 192,
	'1/2': 96,
	'1/4': 48,
	'1/8': 24,
	'1/16': 12,
	'1/32': 6,
	'1/64': 3,
	'1/2 Triplet': 64,
	'1/4 Triplet': 32,
	'1/8 Triplet': 16,
	'1/16 Triplet': 8,
	'Tick': 1,
}
BEAT_TICKS = 48
BEAT_SNAP_PX = 9
METRO_CH = 17
METRO_PITCH = 56
METRO_PROG = 10

# note colors
TRACK_COLORS = [
	{'bright': '#58d5ff', 'dark': '#2c708d'},
	{'bright': '#7da8ff', 'dark': '#4867a2'},
	{'bright': '#9b8cff', 'dark': '#6158a3'},
	{'bright': '#d58cff', 'dark': '#8d59a6'},
	{'bright': '#ff86cf', 'dark': '#9b4d7d'},
	{'bright': '#ff8f8f', 'dark': '#a35656'},
	{'bright': '#ffb172', 'dark': '#a66d42'},
	{'bright': '#ffd166', 'dark': '#a78a39'},
	{'bright': '#d7e36a', 'dark': '#85903b'},
	{'bright': '#9edb6f', 'dark': '#60904a'},
	{'bright': '#65df9a', 'dark': '#3f8d64'},
	{'bright': '#61e1c8', 'dark': '#3c8d7d'},
	{'bright': '#61d9e9', 'dark': '#3d8792'},
	{'bright': '#6fc4ff', 'dark': '#467ea3'},
	{'bright': '#a1b1ff', 'dark': '#5f70a4'},
	{'bright': '#c6a0ff', 'dark': '#785f9f'},
]

class Editor:

	# ----------------------------------------------------
	# Interface
	# ----------------------------------------------------
	def __init__(self, root):
		self.root = root
		root.title('Khantabile')
		root.geometry(f'{min(1320,root.winfo_screenwidth()-40)}x720')
		self.seq = None

		self.history = []
		self.redo_stack = []
		self.hist_limits = {}
		self.track_history_states = {}

		self.play_origin = None
		self.synth = None
		self.temp_sf_dir = None
		self.job = None
		self.selected = None
		self.drag = None

		self.row_height = 17
		self.pan = None
		self.sel_idx = None
		self.track_ends = {}
		self.muted = set()
		self.mixer_window = None
		self.live_notes = {}
		self.selection = set()
		self.box = None
		self.scale = 1.75
		self.beat_origin = 0

		self.metro_on = False
		self.metro_vol = 100
		self.playhead = 0.
		self.song_end = 0
		self.loop_markers = None
		self.marker_labels = []

		self.settings_path = SAVE_DIR / 'settings.json'
		settings = self.read_settings()
		self.follow = tk.BooleanVar(value=settings.get('follow_cursor', True) is not False)
		self.looping = tk.BooleanVar(value=settings.get('loop_playback', True) is not False)
		self.load_latest = tk.BooleanVar(value=settings.get('load_latest_saved_rom', True) is not False)
		self.gray_ghosts = tk.BooleanVar(value=settings.get('gray_ghost_notes', True) is not False)
		paths = self.read_library()
		self.manual_rom_path = paths.get('rom')
		self.latest_rom_path = paths.get('latest_export_rom')

		self.track_drag = None
		self.track_drop = None
		self.audition_job = None
		self.audition_pending = None
		self.audition_pitch = None
		self.skip_release = False

		self.mode = tk.StringVar(value="Selection Mode")
		self.clip_notes = []
		self.clip_controls = []
		self.scrub = None
		self.background = None
		self.right_action = None
		self.pitch_labels = []

		self.lib_rom = None
		self.lib_sf = None
		self.rom_song = None
		self.src_rom = None
		self.saved_bytes = None

		self.dialog_dirs = self.read_dirs()
		self.events_window = None
		self.table = None
		self.row_offsets = {}
		self.event_track = None
		self.seek_update = False
		self.seeking_bar = False
		self.seekbar_resume = False
		self.seq_size = 0

		self.allow_reloc = tk.BooleanVar(value=False)
		self.cap_var = tk.StringVar(value='Sequence Capacity: No ROM Slot')
		self.cap_key = None
		self.check_var = tk.StringVar(value='Sequence Check: No Sequence')

		self.baseline_path = SAVE_DIR / 'validation_baselines.json'
		self.baseline_cache, self.clean_rom_path = self.read_baselines()
		self.clean_rom = None
		self.tried_clean_paths = set()
		self.check_job = None
		self.check_bytes = None

		self.app_icon = tk.PhotoImage(file=str(SAVE_DIR / 'icon.png'))
		self.native_icons = []

		root.iconphoto(True, self.app_icon)
		if os.name == 'nt':
			icon_path = str(SAVE_DIR / 'icon.ico')
			try:
				root.iconbitmap(default=icon_path)
				root.iconbitmap(icon_path)
			except tk.TclError:
				pass

			root.bind('<Map>', self.set_icon, add='+')
			root.after_idle(self.set_icon)

		# file menu
		self.menu_bar = tk.Menu(root, tearoff=False)
		root.configure(menu=self.menu_bar)
		self.file_menu = tk.Menu(self.menu_bar, tearoff=False)
		self.menu_bar.add_cascade(label='File', menu=self.file_menu)

		for name, cmd in [
			('Load ROM (Ctrl+L)', self.load_rom),
			('Export ROM (Ctrl+S)', self.export_rom),
			('Save Sequence', self.save),
			('Load Sequence', self.load_song),
			('Import MIDI...', self.import_midi),
			('Load Soundfont', self.load_soundfont),
		]:
			self.file_menu.add_command(
				label=name,
				command=lambda f=cmd: (self.safe(f), self.canvas.focus_set()),
			)

		self.file_menu.add_separator()
		self.file_menu.add_checkbutton(label='Load Latest Saved ROM', variable=self.load_latest,
										command=self.save_settings)

		# edit mode menu
		self.edit_menu = tk.Menu(self.menu_bar, tearoff=False, postcommand=self.edit_menu_state)
		self.menu_bar.add_cascade(label='Edit', menu=self.edit_menu)
		self.edit_menu.add_command(label='Toggle Edit Mode (N)', command=self.toggle_mode)
		self.edit_menu.add_separator()

		for name, cmd in [
			('Copy Notes + Effects (Ctrl+C)', self.copy),
			('Copy Notes Only', lambda: self.copy(with_effects=False)),
			('Paste (Ctrl+V)', self.paste),
			('Remove Selected Notes (Ctrl+X)', self.cut),
			('Undo (Ctrl+Z)', self.undo),
			('Redo (Ctrl+Y)', self.redo),
		]:
			self.edit_menu.add_command(
				label=name,
				command=lambda f=cmd: (self.safe(f), self.canvas.focus_set()),
			)

		self.edit_menu.add_separator()
		self.edit_menu.add_checkbutton(label='Gray Ghost Notes', variable=self.gray_ghosts, command=self.toggle_ghosts)
		self.edit_menu.add_command(
			label='Clear Song',
			command=lambda: (self.safe(self.clear_song), self.canvas.focus_set()),
		)
		self.edit_menu.add_command(label='Validate Song', command=lambda: self.safe(self.show_report))
		menu = tk.Menu(self.menu_bar, tearoff=False, postcommand=self.struct_menu_update)
		self.struct_menu = menu
		
		# song structure menu
		self.menu_bar.add_cascade(label='Song Structure', menu=menu)
		menu.add_command(label='Song Structure', state='disabled')
		menu.add_separator()

		for label, op in [
			('Insert time at playhead...', 'insert'),
			('Remove time range...', 'remove'),
			('Duplicate time range...', 'duplicate'),
		]:
			menu.add_command(label=label, command=lambda op=op: self.safe(lambda: self.struct_dialog(op)))

		menu.add_separator()
		for label, op in [
			('Set song length...', 'length'),
			('Set loop start at playhead', 'loop_start'),
			('Set loop end at playhead', 'loop_end'),
		]:
			menu.add_command(label=label, command=lambda op=op: self.safe(lambda: self.struct_dialog(op)))

		menu.add_separator()
		menu.add_command(label='Edit Tempo', command=lambda: self.safe(lambda: self.struct_dialog('tempo')))
		menu.add_command(label='Add Instrument Change', command=lambda: (self.safe(self.add_instrument_change), self.canvas.focus_set()))
		menu.add_command(label='Add Tempo Change', command=lambda: self.safe(self.add_tempo_change))
		menu.add_separator()
		menu.add_command(label='Synchronize Loops...', command=lambda: self.safe(self.sync_loops))
		
		# help / about
		self.menu_bar.add_command(label='Help', command=self.show_help)
		self.menu_bar.add_command(
			label='About',
			command=lambda: messagebox.showinfo(
				'About',
				'Khantabile by jay_ts\nVersion: 1.0\nCheck the GitHub for updates and stuff.\nhttps://github.com/saintjr2004/Khantabile',
				parent=self.root,
			),
		)

		# theme picker
		header = ttk.Frame(root)
		header.pack(fill='x', padx=8, pady=(8, 4))
		top_right = ttk.Frame(header)
		top_right.pack(side='left', fill='x')
		ttk.Label(top_right, text='Theme').pack(side='left')
		self.theme = ttk.Combobox(top_right, state='disabled', width=52, height=24)
		self.theme.pack(side='left', padx=3)
		self.theme.bind('<<ComboboxSelected>>', self.choose_theme)
		
		# startup defaults
		ttk.Checkbutton(top_right, text='Follow Cursor', variable=self.follow, command=self.save_settings).pack(side='left', padx=3)

		snapbar = ttk.Frame(root)
		snapbar.pack(fill='x', padx=10)
		ttk.Label(snapbar, text='Note Type').pack(side='left')
		self.duration_snap = ttk.Combobox(snapbar, values=list(NOTE_STEPS), state='readonly', width=22)
		self.duration_snap.set('1/8')
		self.duration_snap.pack(side='left', padx=6)
		self.duration_snap.bind('<<ComboboxSelected>>', self.snap_changed)

		ttk.Label(snapbar, text='Instrument').pack(side='left', padx=(3, 0))
		self.instrument = ttk.Combobox(snapbar, state='disabled', width=30)
		self.instrument.pack(side='left', padx=3)
		self.instrument.bind(
			'<<ComboboxSelected>>',
			lambda e: (self.safe(self.change_inst), self.sync_inst(), self.canvas.focus_set()),
		)
		self.inst_ctx = None
		self.inst_opts = []

		self.inst_markers = []
		self.inst_labels = []

		ttk.Label(snapbar, text='Track').pack(side='left', padx=(8, 3))
		self.track = ttk.Combobox(snapbar, width=10, state='readonly')
		self.track.pack(side='left')
		self.track.bind('<<ComboboxSelected>>', lambda e: (self.change_track(), self.canvas.focus_set()))

		for name, cmd in [('Show Mixer', self.mixer), ('Show Events', self.show_events)]:
			ttk.Button(snapbar, text=name, command=lambda f=cmd: self.safe(f)).pack(side='left', padx=(6, 0))
		self.inst_text = tk.StringVar(value='')

		trackbar = ttk.Frame(root)
		trackbar.pack(fill='x', padx=10, pady=(5, 0))
		self.track_count = ttk.Label(trackbar, text=f'Tracks (0/{MAX_TRACKS})')
		self.track_count.pack(side='left', padx=(0, 6))
		self.track_strip = tk.Canvas(trackbar, height=30, highlightthickness=0,
									bg='#18212c', takefocus=False)
		self.track_strip.pack(side='left', fill='x', expand=True)
		self.track_strip.bind('<Configure>', lambda e: self.draw_track_strip())
		self.track_strip.bind('<Button-1>', self.track_press)
		self.track_strip.bind('<B1-Motion>', self.track_motion)
		self.track_strip.bind('<ButtonRelease-1>', self.track_release)

		self.track_strip.bind('<Button-3>', self.track_context)
		self.track_menu = tk.Menu(root, tearoff=False)
		self.track_menu.add_command(label='Insert New Track')
		self.track_menu.add_command(label='Remove Track')
		ttk.Label(trackbar, text='Drag to reorder / Right-click to edit').pack(side='right', padx=(6, 0))

		# bottom menus
		panel = ttk.Frame(root)
		panel.pack(fill='both', expand=True, padx=8, pady=8)
		f = ttk.Frame(panel)
		f.pack(fill='both', expand=True)
		self.canvas = tk.Canvas(f, bg='#18212c', height=360)
		self.canvas.grid(row=0, column=0, sticky='nsew')
		f.rowconfigure(0, weight=1)
		f.columnconfigure(0, weight=1)

		self.lane = 'Velocity'
		self.bend_drag = None
		self.lane_steps = dict.fromkeys(('Velocity', 'Pitch', 'Vibrato', 'Pan', 'Volume', 'Tremolo', 'Portamento'), '1')
		self.lane_steps['Velocity'] = '2'
		self.bend_center = 0.
		self.bend_pick = None
		self.bend_sel = set()

		self.bend_group = {}
		self.lane_box = None
		self.lane_drag_base = None
		self.lane_pan = None

		lane_buttons = ttk.Frame(f)
		lane_buttons.grid(row=2, column=0, sticky='ew')
		self.lane_var = tk.StringVar(value='Velocity')

		self.lane_tabs = {}
		tab_strip = ttk.Frame(lane_buttons)
		tab_strip.pack(side='left', anchor='s')

		for name in self.lane_steps:
			tab = tk.Button(tab_strip, text=name, padx=6, pady=1, borderwidth=1,
							highlightthickness=0, activebackground='#ffffff',
							activeforeground='#18212c', cursor='hand2',
							command=lambda name=name: self.choose_lane(name))
			tab.pack(side='left', anchor='s', padx=(0, 2))
			tab.bind('<space>', lambda e: self.toggle_play(e, from_button=True))
			tab.bind('<Shift-space>', lambda e: self.toggle_play(e, from_button=True))
			tab.bind('<KeyRelease-space>', lambda e: 'break')
			self.lane_tabs[name] = tab

		self.draw_lane_tabs()
		ttk.Label(lane_buttons, text='Snap').pack(side='left', padx=(12, 3))
		self.lane_snap = ttk.Combobox(
			lane_buttons,
			state='readonly',
			width=6,
			values=[str(i) for i in range(1, 9)],
		)
		self.lane_snap.set('2')
		self.lane_snap.pack(side='left')
		self.lane_snap.bind('<<ComboboxSelected>>', self.lane_snap_change)
		
		# C5/E1 vibrato, separate from C3 bends
		self.vib_panel = ttk.Frame(lane_buttons)
		self.vib_param = tk.StringVar(value='Depth')
		self.vib_picker = ttk.Combobox(
			self.vib_panel,
			textvariable=self.vib_param,
			values=('Depth', 'LFO Rate'),
			width=10,
			state='readonly',
		)
		self.vib_picker.pack(side='left', padx=(8, 4))
		self.vib_picker.bind('<<ComboboxSelected>>', self.switch_vibrato)
		self.vib_info = tk.StringVar(value='')

		ttk.Label(self.vib_panel, textvariable=self.vib_info).pack(side='left', padx=4)
		self.volume_panel = ttk.Frame(lane_buttons)
		self.volume_param = tk.StringVar(value='Master')
		volume_picker = ttk.Combobox(self.volume_panel, textvariable=self.volume_param,
									values=('Master', 'Secondary'), width=10, state='readonly')
		volume_picker.pack(side='left', padx=4)
		volume_picker.bind('<<ComboboxSelected>>', self.switch_vibrato)

		self.vib_ctrls = {}
		self.vel_canvas = tk.Canvas(f, height=85, bg='#303030', highlightthickness=0)
		self.vel_canvas.grid(row=3, column=0, sticky='ew')
		self.vel_canvas.bind('<Button-1>', self.vel_start)
		self.vel_canvas.bind('<Double-Button-1>', self.vel_double)
		self.vel_canvas.bind('<Shift-Button-1>', self.lane_box_start)
		self.vel_canvas.bind('<Shift-Double-Button-1>', self.lane_box_start)
		self.vel_canvas.bind('<Shift-B1-Motion>', self.vel_motion)
		self.vel_canvas.bind('<Shift-ButtonRelease-1>', self.vel_release)
		self.vel_canvas.bind('<B1-Motion>', self.vel_motion)
		self.vel_canvas.bind('<ButtonRelease-1>', self.vel_release)
		self.vel_canvas.bind('<Configure>', lambda e: self.draw_vel())

		self.vel_canvas.bind('<Button-2>', self.lane_pan_start)
		self.vel_canvas.bind('<B2-Motion>', self.lane_pan_motion)
		self.vel_canvas.bind('<ButtonRelease-2>', self.lane_pan_end)
		self.vel_canvas.bind('<Button-3>', self.lane_pan_start)
		self.vel_canvas.bind('<B3-Motion>', self.lane_pan_motion)
		self.vel_canvas.bind('<ButtonRelease-3>', self.lane_pan_end)
		self.vel_canvas.bind('<MouseWheel>', self.lane_wheel)
		self.vel_canvas.bind('<Button-4>', self.lane_wheel)
		self.vel_canvas.bind('<Button-5>', self.lane_wheel)

		self.vel_drag = None
		self.vol_ctrls = {}
		self.vol_refs = {}

		for orient, cmd, loc in [
			('horizontal', self.canvas.xview, (1, 0)),
			('vertical', self.canvas.yview, (0, 1)),
		]:
			sb = ttk.Scrollbar(f, orient=orient, command=cmd)
			sb.grid(row=loc[0], column=loc[1], sticky='ew' if orient == 'horizontal' else 'ns')
			self.canvas.configure(**{('x' if orient == 'horizontal' else 'y') + 'scrollcommand': (lambda a, b, sb=sb: self.scroll_x(sb, a, b)) if orient == 'horizontal' else lambda a, b, sb=sb: self.scroll_y(sb, a, b)})

		self.canvas.bind('<Button-1>', self.pick)
		self.canvas.bind('<Double-Button-1>', self.double_note)
		self.canvas.bind('<B1-Motion>', self.drag_motion)
		self.canvas.bind('<ButtonRelease-1>', self.drag_release)
		self.canvas.bind('<Escape>', self.cancel_drag)
		self.canvas.bind('<Button-2>', self.pan_start)
		self.canvas.bind('<B2-Motion>', self.pan_motion)
		self.canvas.bind('<ButtonRelease-2>', self.pan_end)
		self.canvas.bind('<Button-3>', self.right_start)
		self.canvas.bind('<B3-Motion>', self.right_motion)
		self.canvas.bind('<ButtonRelease-3>', self.right_release)
		self.canvas.bind('<Up>', lambda e: self.vertical_key(1))

		self.canvas.bind('<Down>', lambda e: self.vertical_key(-1))
		self.canvas.bind('<Left>', lambda e: self.horizontal_key(-1))
		self.canvas.bind('<Right>', lambda e: self.horizontal_key(1))
		self.canvas.bind('<Control-a>', self.select_all)
		self.canvas.bind('<Control-A>', self.select_all)
		self.canvas.bind('<Control-MouseWheel>', self.zoom)
		self.canvas.bind('<Control-Button-4>', self.zoom)
		self.canvas.bind('<Control-Button-5>', self.zoom)
		self.canvas.bind('<Control-Up>', lambda e: self.octave_key(1))
		self.canvas.bind('<Control-Down>', lambda e: self.octave_key(-1))
		for suffix in ('MouseWheel', 'Button-4', 'Button-5'):
			self.canvas.bind(f'<Shift-{suffix}>', self.tick_wheel)
			self.canvas.bind(f'<Control-Alt-{suffix}>', self.velocity_wheel)
			self.vel_canvas.bind(f'<Control-Alt-{suffix}>', self.velocity_wheel)
		self.canvas.bind('<Motion>', self.snap_hover)
		self.canvas.bind('<Leave>', lambda e: self.canvas.delete('snap_preview'))
		self.canvas.bind('<Configure>', lambda e: self.draw_snap_grid())

		transport_bar = ttk.Frame(root)
		transport_bar.pack(fill='x', padx=8, pady=(0, 2))
		self.transport_text = tk.StringVar(value='Frames: 0 / 0     |     Loop Range: -')
		ttk.Label(transport_bar, textvariable=self.transport_text).pack(side='left')
		cap_row = ttk.Frame(root)
		cap_row.pack(fill='x', padx=8, pady=(0, 2), after=transport_bar)
		self.cap_label = ttk.Label(cap_row, textvariable=self.cap_var)
		self.cap_label.pack(side='left', padx=(0, 8))

		self.cap_bar = ttk.Progressbar(cap_row, length=160, maximum=100)
		self.cap_bar.pack(side='left')
		self.loop_check_label = ttk.Label(cap_row, textvariable=self.check_var)
		self.loop_check_label.pack(side='right')
		self.status = tk.StringVar(value='Open jojobanr1.zip to browse themes.')
		ttk.Label(transport_bar, textvariable=self.status).pack(side='right')
		self.seek_scale = tk.Canvas(root, height=22, highlightthickness=0, bg='#eaeaea', takefocus=False)
		self.seek_scale.pack(fill='x', padx=8, pady=(0, 4), before=transport_bar)
		self.seek_scale.bind('<Configure>', lambda e: self.draw_seek_bar())

		self.canvas.bind('<Shift-Button-1>', self.pick)
		self.canvas.bind('<Shift-Double-Button-1>', self.pick)
		self.canvas.bind('<Shift-B1-Motion>', self.drag_motion)
		self.canvas.bind('<Shift-ButtonRelease-1>', self.drag_release)
		self.seek_scale.bind('<ButtonPress-1>', self.seekbar_down)
		self.seek_scale.bind('<B1-Motion>', self.seekbar_drag)
		self.seek_scale.bind('<ButtonRelease-1>', self.seekbar_up)

		footer = ttk.Frame(root)
		footer.pack(fill='x', padx=8, pady=4)
		self.play_button = ttk.Button(
			footer,
			text='Play',
			command=lambda: (self.safe(self.play), self.canvas.focus_set()),
		)
		self.play_button.pack(side='left', padx=3)
		self.stop_button = ttk.Button(
			footer,
			text='Stop',
			command=lambda: (self.safe(self.stop), self.canvas.focus_set()),
		)
		self.stop_button.pack(side='left', padx=3)
		self.stop_button.bind('<ButtonRelease-1>', self.stop_release)

		ttk.Checkbutton(footer, text='Loop Playback', variable=self.looping, command=self.loop_changed).pack(
			side='left',
			padx=6,
		)
		self.mode_label = ttk.Label(footer, textvariable=self.mode)
		self.mode_label.pack(side='right', padx=3)
		
		# hotkeys
		root.bind_all('<space>', self.toggle_play)
		root.bind_all('<Shift-space>', self.toggle_play)
		root.bind_all('<Control-s>', self.export_rom_key)
		root.bind_all('<Control-S>', self.export_rom_key)
		root.bind_all('<Control-l>', self.load_rom_key)
		root.bind_all('<Control-L>', self.load_rom_key)

		for key, fn in [
			('<Up>', lambda: self.vertical_key(1)),
			('<Down>', lambda: self.vertical_key(-1)),
			('<Left>', lambda: self.horizontal_key(-1)),
			('<Right>', lambda: self.horizontal_key(1)),
		]:
			root.bind(
				key,
				lambda e, f=fn: f() if isinstance(e.widget, (ttk.Button, ttk.Frame, tk.Tk)) else None,
			)

		for key, fn in [
			('<n>', self.toggle_mode),
			('<N>', self.toggle_mode),
			('<Control-x>', self.cut),
			('<Control-c>', self.copy),
			('<Control-v>', self.paste),
			('<Control-z>', self.undo),
			('<Control-y>', self.redo),
		]:
			self.canvas.bind(key, fn)
			root.bind_all(
				key,
				lambda e, f=fn: f(e) if not isinstance(
					e.widget,
					(tk.Entry, ttk.Entry, ttk.Combobox, tk.Text),
				) else None,
			)

		for widget in top_right.winfo_children() + snapbar.winfo_children() + footer.winfo_children():
			if isinstance(widget, ttk.Button):
				widget.bind('<space>', lambda e: self.toggle_play(e, from_button=True))
				widget.bind('<Shift-space>', lambda e: self.toggle_play(e, from_button=True))
				widget.bind('<KeyRelease-space>', lambda e: 'break')

		root.protocol('WM_DELETE_WINDOW', self.close)


	# ----------------------------------------------------
	# Transport and Event Windows
	# ----------------------------------------------------
	def is_playing(self):
		return self.job is not None or self.play_origin is not None

	def toggle_play(self, e=None, from_button=False):
		if e is not None and not from_button and isinstance(
			e.widget,
			(tk.Entry, ttk.Entry, ttk.Combobox, tk.Text, ttk.Checkbutton, ttk.Button),
		):
			return

		self.safe(lambda: self.stop(keep_pos=bool(getattr(e, 'state', 0) & 1)) if self.is_playing() else self.play())
		return 'break'

	def stop_release(self, e):
		if not getattr(e, 'state', 0) & 1:
			return None
		e.widget.state(['!pressed'])
		if 0 <= e.x < e.widget.winfo_width() and 0 <= e.y < e.widget.winfo_height():
			self.safe(lambda: self.stop(keep_pos=True))
			self.canvas.focus_set()

		return 'break' 

	# title stuff
	def set_icon(self, event=None, window=None):
		window = self.root if window is None else window
		if os.name != 'nt' or (event is not None and event.widget is not window):
			return

		import ctypes
		from ctypes import wintypes

		try:
			user32 = ctypes.WinDLL('user32', use_last_error=True)
			user32.GetAncestor.argtypes = [wintypes.HWND, wintypes.UINT]
			user32.GetAncestor.restype = wintypes.HWND
			user32.GetSystemMetrics.argtypes = [ctypes.c_int]
			user32.GetSystemMetrics.restype = ctypes.c_int
			user32.LoadImageW.argtypes = [
				wintypes.HINSTANCE,
				wintypes.LPCWSTR,
				wintypes.UINT,
				ctypes.c_int,
				ctypes.c_int,
				wintypes.UINT,
			]
			user32.LoadImageW.restype = wintypes.HANDLE

			user32.SendMessageW.argtypes = [wintypes.HWND, wintypes.UINT, ctypes.c_size_t, ctypes.c_ssize_t]
			user32.SendMessageW.restype = ctypes.c_ssize_t
			hwnd = user32.GetAncestor(window.winfo_id(), 2)
			if not hwnd:
				return

			if not self.native_icons:
				path = str(SAVE_DIR / 'icon.ico')
				for kind, cx, cy in [(0, 49, 50), (1, 11, 12)]:
					icon = user32.LoadImageW(
						None,
						path,
						1,
						user32.GetSystemMetrics(cx),
						user32.GetSystemMetrics(cy),
						0x10,
					)

					if icon:
						self.native_icons.append((kind, icon))

			for kind, icon in self.native_icons:
				user32.SendMessageW(hwnd, 0x80, kind, icon)
		except (OSError, AttributeError, tk.TclError, ValueError):
			pass

	def export_rom_key(self, e=None):
		self.safe(self.export_rom)
		self.canvas.focus_set()
		return 'break'

	def load_rom_key(self, e=None):
		self.safe(self.load_rom)
		self.canvas.focus_set()
		return 'break'

	# event/instrument commands window
	def show_events(self):
		if self.events_window is not None and self.events_window.winfo_exists():
			self.events_window.deiconify()
			self.events_window.lift()
			self.fill_events()
			return

		w = tk.Toplevel(self.root)
		w.title('Track Events and Instruments')
		w.transient(self.root)
		self.events_window = w
		
		style = ttk.Style(w)
		style.configure('Events.TNotebook.Tab', padding=(8, 5))
		tabs = ttk.Notebook(w, style='Events.TNotebook')
		tabs.pack(fill='both', expand=True, padx=6, pady=6)
		f = ttk.Frame(tabs)
		g = ttk.Frame(tabs)
		tabs.add(f, text='Events')
		tabs.add(g, text='Instrument IDs')

		# keep the track picker next to the tabs
		header = ttk.Frame(tabs)
		self.event_track = ttk.Combobox(header, width=5, state='readonly')
		self.event_track.pack(side='right')
		ttk.Label(header, text='Show For Track').pack(side='right', padx=(0, 5))
		self.event_track.set(self.track.get())
		self.event_track.bind('<<ComboboxSelected>>', lambda e: self.safe(self.fill_events))
		header.place(relx=1, x=-5, y=2, anchor='ne')
		header.lift()

		# leave room for both tabs and the picker
		w.update_idletasks()
		w.minsize(tabs.winfo_reqwidth() + header.winfo_reqwidth() + 22, 150)
		cols = ('offset', 'tick', 'kind', 'value', 'bytes')
		table = ttk.Treeview(f, columns=cols, show='headings', height=18)

		for c in cols:
			table.heading(c, text=c.title())
			table.column(c, width=100 if c != 'bytes' else 250, anchor='center')
		table.pack(side='left', fill='both', expand=True)
		sb = ttk.Scrollbar(f, command=table.yview)
		sb.pack(side='right', fill='y')
		table.configure(yscrollcommand=sb.set)
		table.bind('<Double-1>', lambda e: self.safe(lambda: self.edit_event(table.identify_row(e.y))))
		table.bind('<Button-3>', self.event_context)

		self.table = table
		cols = ('native', 'id', 'name', 'hex', 'sf2', 'first', 'count')
		self.ids_table = ttk.Treeview(g, columns=cols, show='headings', height=15)

		for c, title, width in zip(
			cols,
			('Native Bank', 'ID', 'Instrument', 'Hex ID', 'SF2 Bank', 'First Tick', 'Preview Notes'),
			(80, 50, 180, 65, 75, 80, 90),
		):
			self.ids_table.heading(c, text=title)
			self.ids_table.column(c, width=width, anchor='center')

		self.ids_table.pack(fill='both', expand=True)

		def close():
			self.table = None
			self.ids_table = None
			self.event_track = None
			self.row_offsets = {}
			w.destroy()
			self.events_window = None

		w.protocol('WM_DELETE_WINDOW', close)
		self.fill_events()

	def event_info(self, item):
		offset = self.row_offsets.get(item)
		if offset is None or not self.seq:
			return None

		track = int(self.event_track.get())
		tick = int(self.table.set(item, 'tick'))
		return track, tick, self.seq.event(offset)

	def event_context(self, e):
		if not self.seq:
			return
		item = self.table.identify_row(e.y)
		if item:
			self.table.selection_set(item)

		info = self.event_info(item)
		editable = info and info[2].raw[0] in CTRL_LIMITS and not self.is_playing()
		menu = tk.Menu(self.events_window, tearoff=False)
		menu.add_command(label='Edit Value', state='normal' if editable else 'disabled', command=lambda: self.safe(lambda: self.edit_event(item)))
		menu.add_command(label='Insert Command', state='disabled' if self.is_playing() else 'normal', command=lambda: self.safe(self.insert_event))
		menu.add_command(label='Remove Command', state='normal' if editable else 'disabled', command=lambda: self.safe(lambda: self.remove_event(item)))
		menu.add_command(label='Move to Playhead', state='normal' if editable else 'disabled', command=lambda: self.safe(lambda: self.move_event(item)))
		menu.add_command(label='Seek to Command', state='normal' if info else 'disabled', command=lambda: self.seek(info[1]))

		try:
			menu.tk_popup(e.x_root, e.y_root)
		finally:
			menu.grab_release()

	def controller_prompt(self, track, tick, op, value):
		if op == 0xc4:
			return self.instrument_prompt('Instrument Change', track, tick, 0, value)
		lo, hi = CTRL_LIMITS[op]
		if lo < 0 and value > 127:
			value -= 256

		parent = self.events_window or self.root
		if op == 0xc1:
			bpm = simpledialog.askfloat('Tempo Change', 'BPM', initialvalue=round(value * BPM_FACTOR, 3),
										minvalue=BPM_FACTOR, maxvalue=65535 * BPM_FACTOR, parent=parent)
			return None if bpm is None else max(1, min(65535, round(bpm / BPM_FACTOR)))

		hint = {0xc2: 'Only bank 0 is supported', 0xdd: 'Relative semitones (adds to the current transpose)',
				0xe0: '0 = off, 1 = reset', 0xe7: 'Signed native value (64 = neutral)',
				0xc9: 'Raw native value (preview not supported)', 0xc7: '0 = left, 64 = center, 127 = right'}.get(op, '')
		return simpledialog.askinteger(NAMES[op], f'Track {track} | Tick {tick}\nValue ({lo} to {hi})\n{hint}',
										initialvalue=max(lo, min(hi, value)), minvalue=lo, maxvalue=hi, parent=parent)

	def commit_controller(self, candidate):
		old = self.seq.bytes()
		if candidate.bytes() == old:
			return

		validate(candidate.bytes()).require()
		cursor = self.playhead
		self.seq = candidate
		self.record_edit(old)
		self.refresh(keep_play=True)
		self.seek(cursor)

	def edit_event(self, item):
		if self.is_playing():
			return
		info = self.event_info(item)
		if not info:
			return

		track, tick, event = info
		op = event.raw[0]
		if op not in CTRL_LIMITS:
			return self.edit_duration(item)

		self.edit_controller(track, tick, event)

	def edit_controller(self, track, tick, event):
		if self.is_playing():
			return
		op = event.raw[0]
		value = self.controller_prompt(track, tick, op, event.value)
		if value is None:
			return

		candidate = Sequence(self.seq.bytes())
		candidate.edit_ctrl(track, tick, event.offset, value, op)
		self.commit_controller(candidate)

	def insert_controller(self, track, tick, op):
		trace = self.seq.full_trace(track, tick + 1)[1]
		# reuse a command already at this tick
		existing = next((e for t, e in reversed(trace) if t == tick and e.raw[0] == op), None)
		if existing:
			return self.edit_controller(track, tick, existing)

		default = next((e.value for t, e in reversed(trace) if t <= tick and e.raw[0] == op), CTRL_DEFAULTS.get(op, 0))
		if op == 0xc1 and not default:
			default = round(120 / BPM_FACTOR)
		value = self.controller_prompt(track, tick, op, default)
		if value is None:
			return

		candidate = Sequence(self.seq.bytes())
		candidate.edit_ctrl(track, tick, None, value, op, scoped=True)
		self.commit_controller(candidate)

	def insert_event(self):
		if not self.seq or self.is_playing():
			return
		track, tick = int(self.event_track.get()), round(self.playhead)
		ops = list(CTRL_LIMITS)

		class Picker(simpledialog.Dialog):
			def body(dialog, frame):
				ttk.Label(frame, text=f'Track {track} | Tick {tick}').pack(anchor='w')
				dialog.pick = ttk.Combobox(frame, state='readonly', width=32,
											values=[f'{op:02X} - {NAMES[op]}' for op in ops])
				dialog.pick.pack(fill='x')
				dialog.pick.current(0)
				return dialog.pick

			def apply(dialog):
				dialog.result = ops[dialog.pick.current()]

		op = Picker(self.events_window, 'Insert Command at Playhead').result
		if op is not None:
			self.insert_controller(track, tick, op)

	def add_tempo_change(self):
		if not self.seq or self.is_playing():
			return

		# keep global tempo on its existing track if possible
		track = next((t for t in self.seq.pointers if any(e.raw[0] == 0xc1 for _, e in self.seq.timeline(t)[1])), int(self.track.get()))
		self.insert_controller(track, round(self.playhead), 0xc1)

	def remove_event(self, item):
		info = self.event_info(item)
		if not info or self.is_playing():
			return

		track, tick, event = info
		if event.raw[0] not in CTRL_LIMITS:
			return
		if not messagebox.askyesno('Remove Command', f'Remove {event.kind} at tick {tick}? Native repeats will also change.', parent=self.events_window):
			return

		candidate = Sequence(self.seq.bytes())
		candidate.edit_ctrl(track, tick, event.offset, None, event.raw[0])
		self.commit_controller(candidate)

	def move_event(self, item):
		info = self.event_info(item)
		if not info or self.is_playing():
			return

		track, tick, event = info
		target = round(self.playhead)
		op = event.raw[0]
		if op not in CTRL_LIMITS or target == tick:
			return
		if not messagebox.askyesno('Move Command', 'Move this native command? Repeated occurrences will also change.', parent=self.events_window):
			return

		candidate = Sequence(self.seq.bytes())
		candidate.edit_ctrl(track, tick, event.offset, None, op)
		if any(t == target and e.raw[0] == op for t, e in candidate.full_trace(track, target+1)[1]):
			raise ValueError('There is already a command of this type at the playhead.')

		value = event.value - 256 if CTRL_LIMITS[op][0] < 0 and event.value > 127 else event.value
		candidate.edit_ctrl(track, target, None, value, op, scoped=True)
		self.commit_controller(candidate)

	def fill_events(self, timelines=None):
		if self.table is None:
			return
		self.table.delete(*self.table.get_children())
		self.ids_table.delete(*self.ids_table.get_children())
		self.row_offsets = {}
		tracks = [str(t) for t in self.seq.pointers] if self.seq else []
		self.event_track.configure(values=tracks, state='readonly' if tracks else 'disabled')

		if not tracks:
			self.event_track.set('')
			return
			
		# fall back if the viewed track got removed
		if self.event_track.get() not in tracks:
			self.event_track.set(self.track.get() if self.track.get() in tracks else tracks[0])
		track = int(self.event_track.get())
		notes, events = (timelines[track] if timelines is not None else
						self.seq.timeline(track, until_tick=self.track_ends.get(track)))
						
		# only list each native command once
		seen = set()
		for tick, e in events:
			if e.offset in seen:
				continue
			seen.add(e.offset)
			i = self.table.insert(
				'',
				'end',
				values=(f'0x{e.offset:04X}', tick, e.kind, e.value, e.raw.hex(' ').upper()),
			)
			self.row_offsets[i] = e.offset

		for b, p in self.inst_pairs(notes):
			matches = [n for n in notes if (n.bank, n.program) == (b, p)]
			self.ids_table.insert(
				'',
				'end',
				values=(
					b // 2,
					p,
					inst_name(b // 2, p),
					f'0x{p:02X}',
					b,
					min(n.tick for n in matches),
					len(matches),
				),
			)

		self.events_window.title(f'Track {track} - Events and Instruments')
		self.sync_event_selection(self.selected)

	def sync_event_selection(self, offset, scroll=False):
		# don't highlight events from a different track
		if self.table is None or self.event_track.get() != self.track.get():
			return
		if self.table.selection():
			self.table.selection_remove(*self.table.selection())
		for item, o in self.row_offsets.items():
			if o == offset:
				self.table.selection_set(item)
				if scroll:
					self.table.see(item)
				break

	def draw_seek_bar(self):
		if not hasattr(self, 'seek_scale'):
			return
		c = self.seek_scale
		w = max(20, c.winfo_width())
		c.delete('all')
		x = 8 + (w - 16) * self.playhead / max(1, self.song_end)
		c.create_line(8, 11, w - 8, 11, fill='#a6a6a6', width=5, capstyle='round')
		c.create_line(8, 11, x, 11, fill='#2479bb', width=5, capstyle='round')
		c.create_oval(x - 6, 5, x + 6, 17, fill='#2479bb', outline='#174a76')

	def seekbar_down(self, e):
		if not self.seq:
			return 'break'
		self.seeking_bar = True
		self.seekbar_resume = self.is_playing()
		self.halt_audio()
		self.seekbar_drag(e)

		return 'break'

	def seekbar_drag(self, e):
		if self.seq and self.seeking_bar:
			w = max(20, self.seek_scale.winfo_width())
			self.update_playhead(round(max(0, min(1, (e.x - 8) / (w - 16))) * self.song_end), follow=True)
		return 'break'

	def seekbar_up(self, e):
		if not self.seeking_bar:
			return 'break'
		self.seekbar_drag(e)
		resume = self.seekbar_resume
		self.seeking_bar = False
		self.seekbar_resume = False

		if resume:
			self.play_origin = self.playhead
			self.play(resume=True)
		self.canvas.focus_set()
		return 'break'

	def change_track(self):
		self.set_metro(False)
		running = self.is_playing()
		self.refresh(keep_play=running)
		if running:
			self.play(resume=True)


	# ----------------------------------------------------
	# Native Track Arrangement
	# ----------------------------------------------------
	def track_palette(self, track):
		return TRACK_COLORS[(int(track) - 1) % len(TRACK_COLORS)]

	def track_fill(self, track, active=False):
		palette = self.track_palette(track)
		return palette['bright'] if active else palette['dark']

	def draw_track_strip(self):
		c = self.track_strip
		c.delete('all')
		self.track_count.configure(text=f'Tracks ({len(self.seq.pointers) if self.seq else 0}/{MAX_TRACKS})')
		if not self.seq:
			c.create_text(8, 15, text='No sequence loaded', fill='#a0aab7', anchor='w')
			return

		tracks = list(self.seq.pointers)
		width = max(1, c.winfo_width()) / len(tracks)

		for i, t in enumerate(tracks):
			left, right = i * width + 2, (i + 1) * width - 2
			active = str(t) == self.track.get()
			dragging = self.track_drag is not None and self.track_drag[0] == t and self.track_drop is not None
			c.create_rectangle(left, 2, max(left, right), 28,
								fill=self.track_fill(t, active),
								outline='#f5b65c' if dragging else '#17282b', width=2)
			c.create_text((left + right) / 2, 15, text=str(t),
							fill='#18212c' if active else '#f7fbff', font=('TkDefaultFont', 9, 'bold'))

		if self.track_drop is not None and self.track_drag is not None:
			source = tracks.index(self.track_drag[0])
			if self.track_drop != source:
				x = (self.track_drop + (self.track_drop > source)) * width
				x = max(2, min(c.winfo_width() - 2, x))
				c.create_line(x, 1, x, 29, fill='#f5b65c', width=4)

	def track_index_at(self, x, clamp=False):
		if not self.seq:
			return None
		width = max(1, self.track_strip.winfo_width())
		if not clamp and not 0 <= x < width:
			return None

		return max(0, min(len(self.seq.pointers) - 1, int(x * len(self.seq.pointers) / width)))

	def track_press(self, e):
		i = self.track_index_at(e.x)
		if i is not None:
			self.track_drag = (list(self.seq.pointers)[i], e.x)
			self.track_drop = None
		return 'break'

	def track_motion(self, e):
		if self.track_drag is not None and not self.is_playing() and (self.track_drop is not None or abs(e.x - self.track_drag[1]) >= 5):
			self.track_drop = self.track_index_at(e.x, clamp=True)
			self.track_strip.configure(cursor='fleur')
			self.draw_track_strip()

		return 'break'

	def track_release(self, e):
		drag, target = self.track_drag, self.track_drop
		self.track_drag = self.track_drop = None
		self.track_strip.configure(cursor='')

		if drag is not None and self.seq and drag[0] in self.seq.pointers:
			tracks = list(self.seq.pointers)
			source = tracks.index(drag[0])

			if target is not None and not self.is_playing():
				target = self.track_index_at(e.x, clamp=True)
				if source != target:
					self.safe(lambda: self.edit_tracks('move', drag[0], target))
				else:
					self.track.set(str(drag[0]))
					self.change_track()
			else:
				self.track.set(str(drag[0]))
				self.change_track()

		self.draw_track_strip()
		self.canvas.focus_set()
		return 'break'

	def track_context(self, e):
		i = self.track_index_at(e.x)
		if i is None:
			return 'break'

		t = list(self.seq.pointers)[i]
		n = len(self.seq.pointers)
		stopped = not self.is_playing()
		menu = self.track_menu
		menu.entryconfigure(0, state='normal' if stopped and n < MAX_TRACKS else 'disabled',
							command=lambda: self.safe(lambda: self.edit_tracks('insert', t)))
		menu.entryconfigure(1, state='normal' if stopped and n > 1 else 'disabled',
							command=lambda: self.safe(lambda: self.edit_tracks('remove', t)))

		try:
			menu.tk_popup(e.x_root, e.y_root)
		finally:
			menu.grab_release()

		return 'break'

	def edit_tracks(self, operation, track, target=None):
		if not self.seq or self.is_playing() or track not in self.seq.pointers:
			return
		tracks = list(self.seq.pointers)
		source = tracks.index(track)
		order = tracks[:]

		if operation == 'move':
			if target is None or not 0 <= target < len(order) or target == source:
				return
			order.insert(target, order.pop(source))
			active = target + 1
		elif operation == 'insert':
			if len(order) >= MAX_TRACKS:
				return
			order.insert(source + 1, None)
			active = source + 2
		elif operation == 'remove':
			if len(order) <= 1:
				return
			order.remove(track)
			active = min(source + 1, len(order))

			if any(e.raw[0] == 0xc1 for _, e in self.seq.timeline(track)[1]):
				if not messagebox.askyesno('Remove Track', 'This track contains global tempo commands. Removing it may change the song tempo. Continue?', parent=self.root, default='no'):
					return
		else:
			raise ValueError('Unknown track edit')

		old = self.seq.bytes()
		candidate = arrange_tracks(self.seq, order)
		
		# check before swapping sequences
		ends = preview_ends(candidate)
		if candidate.bytes() == old:
			return

		mixer_open = self.mixer_window is not None
		self.track_history_states[old] = (int(self.track.get()), set(self.muted))
		self.close_mixer()
		self.seq = candidate
		self.record_edit(old)
		self.track_ends = ends
		
		# move the mute states with their tracks
		self.muted = {i for i, t in enumerate(order, 1) if t in self.muted}
		self.vol_refs.clear()
		self.track['values'] = list(candidate.pointers)
		self.track.set(str(active))
		self.track_history_states[candidate.bytes()] = (active, set(self.muted))
		self.refresh()

		if mixer_open:
			self.mixer()
		self.canvas.focus_set()
		self.status.set({'move': 'Track Reordered', 'insert': 'Track Inserted', 'remove': 'Track Removed'}[operation])

	# ----------------------------------------------------
	# Instrument Controls
	# ----------------------------------------------------
	def sync_inst(self):
		if not self.seq or not hasattr(self, 'inst_states'):
			return
		assigned = [a for a in self.inst_states if a[3] is not None]
		current = next((a for a in reversed(assigned) if a[0] <= self.playhead), assigned[0] if assigned else self.inst_states[0])
		_, bank, program, offset = current
		context = (bank, program, offset)
		enabled = offset is not None and not self.is_playing()

		if context != self.inst_ctx:
			self.inst_ctx = context
			self.inst_opts = sorted(CATALOG.get(bank, set()) | {program})
			self.instrument['values'] = [f'{p:02d} - {inst_name(bank,p)}' for p in self.inst_opts]
			self.instrument.current(self.inst_opts.index(program))

		self.instrument.configure(state='readonly' if enabled else 'disabled')

	def change_inst(self):
		if self.is_playing() or not self.inst_ctx:
			return
		bank, old_program, offset = self.inst_ctx
		i = self.instrument.current()
		if offset is None or i < 0:
			return

		program = self.inst_opts[i]
		if program == old_program:
			return

		old = self.seq.bytes()
		tick = self.playhead
		self.seq.edit_program(offset, program)
		self.record_edit(old)
		self.refresh(keep_play=True)
		self.seek(tick)
		self.status.set(f'Track {self.track.get()}: ID {program} - {inst_name(bank,program)}')

	def instrument_prompt(self, title, track, tick, bank, program):
		options = sorted(CATALOG.get(bank, ()))
		if not options:
			raise ValueError('No supported instruments in this bank.')

		class Picker(simpledialog.Dialog):
			def body(dialog, frame):
				ttk.Label(frame, text=f'Track {track} | Tick {tick} | Bank {bank}').pack(anchor='w', pady=(0, 8))
				ttk.Label(frame, text='Instrument').pack(anchor='w')
				dialog.choice = ttk.Combobox(frame, state='readonly', width=32,
											values=[f'{p:02d} - {inst_name(bank, p)}' for p in options])
				dialog.choice.pack(fill='x')
				dialog.choice.current(options.index(program) if program in options else 0)

				return dialog.choice

			def apply(dialog):
				dialog.result = options[dialog.choice.current()]

		return Picker(self.root, title).result

	def add_instrument_change(self):
		if not self.seq or self.is_playing():
			return
		track, tick = int(self.track.get()), round(self.playhead)
		_, bank, program, _ = self.seq.program_target(track, tick)
		choice = self.instrument_prompt('Add Instrument Change', track, tick, bank, program)
		if choice is None:
			return

		old = self.seq.bytes()
		self.seq.add_program(track, tick, choice)
		self.finish_instrument_edit(old, tick, bank, choice)

	def finish_instrument_edit(self, old, tick, bank, program):
		self.record_edit(old)
		self.refresh(keep_play=True)
		self.seek(tick)
		self.status.set(f'Track {self.track.get()}: ID {program} - {inst_name(bank, program)}')

	def edit_instrument_marker(self, marker):
		if self.is_playing():
			return
		tick, _, _, bank, program, offset = marker
		track = int(self.track.get())
		choice = self.instrument_prompt('Edit Instrument Change', track, tick, bank, program)
		if choice is None or choice == program:
			return

		old = self.seq.bytes()
		self.seq.edit_program(offset, choice)
		self.finish_instrument_edit(old, tick, bank, choice)

	def instrument_label_at(self, e):
		if e.x < 65:
			return None
		x, y = self.canvas.canvasx(e.x), self.canvas.canvasy(e.y)
		hits = self.canvas.find_overlapping(x, y, x, y)

		# only the label opens the instrument picker
		return next((m for m in reversed(self.inst_markers) if m[2] in hits), None)

	def draw_inst_marks(self):
		c = self.canvas
		self.inst_markers = []
		self.inst_labels = []
		self.tempo_markers = []
		ends = []
		bank = 0

		# show every native program command even if the value repeats
		for tick, event in self.events:
			if event.kind == 'Bank':
				bank = event.value
				continue
			if event.kind != 'Instrument':
				continue

			program, offset = event.value, event.offset
			x = 65 + tick * self.scale
			c.create_line(x, 0, x, 128 * self.row_height, fill='#ff8c28', width=2, tags='instrument_marker')
			row = next((i for i, end in enumerate(ends) if end + 5 < x), len(ends))
			y = 25 + row * 16
			label = c.create_text(
				x + 4,
				c.canvasy(0) + y,
				text=inst_name(bank, program),
				anchor='nw',
				fill='#ff9b44',
				font=('TkDefaultFont', 9, 'bold'),
				tags='instrument_marker',
			)

			right = c.bbox(label)[2]
			if row == len(ends):
				ends.append(right)
			else:
				ends[row] = right

			self.inst_markers.append((tick, x, label, bank, program, offset))
			self.inst_labels.append((label, x + 4, y))

	def draw_tempo_marks(self, timelines):
		c = self.canvas
		ends = []

		for track in self.seq.pointers:
			for tick, event in timelines[track][1]:
				if event.raw[0] != 0xc1:
					continue
				x = 65 + tick * self.scale
				c.create_line(x, 0, x, 128 * self.row_height, fill='#8ee8a2', dash=(4, 3), tags='tempo_marker')
				row = next((i for i, end in enumerate(ends) if end + 5 < x), len(ends))
				y = 62 + row * 16
				label = c.create_text(x+4, c.canvasy(0)+y, text=f'{event.value * BPM_FACTOR:.2f} BPM',
										anchor='nw', fill='#8ee8a2', font=('TkDefaultFont', 9, 'bold'))

				right = c.bbox(label)[2]
				if row == len(ends):
					ends.append(right)
				else:
					ends[row] = right

				self.inst_labels.append((label, x+4, y))
				self.tempo_markers.append((track, tick, label, event))

	def tempo_label_at(self, e):
		if e.x < 65:
			return None
		x, y = self.canvas.canvasx(e.x), self.canvas.canvasy(e.y)
		hits = self.canvas.find_overlapping(x, y, x, y)
		return next((m for m in reversed(getattr(self, 'tempo_markers', [])) if m[2] in hits), None)

	def marker_seek(self, e):
		if e.x < 65:
			return False
		tempo = self.tempo_label_at(e)
		if tempo:
			self.skip_release = True
			self.seek(tempo[1])
			return True

		label = self.instrument_label_at(e)
		if self.mode.get() != 'Selection Mode' and label is None:
			return False

		x = self.canvas.canvasx(e.x)
		y = self.canvas.canvasy(e.y)
		hits = self.canvas.find_overlapping(x, y, x, y)
		candidates = [m for m in self.inst_markers if abs(m[1] - x) <= 4 or m[2] in hits]
		if not candidates:
			return False

		tick = (label or min(candidates, key=lambda m: abs(m[1] - x)))[0]
		self.set_selection(set())
		self.skip_release = True
		self.seek(tick)
		return True

	def inst_pairs(self, notes=None):
		return sorted({(n.bank, n.program) for n in (self.notes if notes is None else notes)})

	def update_inst_text(self):
		pairs = self.inst_pairs()
		selected = self.inst_pairs([self.notes[i] for i in self.selection]) if self.selection else []
		shown = selected or pairs
		prefix = 'Selected: ' if selected else 'Track: '
		text = ', '.join(f'ID {p}' for b, p in shown[:2])

		if len(shown) > 2:
			text += f' +{len(shown)-2} more'
		self.inst_text.set(prefix + text if shown else 'No notes')

	def cancel_audition(self):
		for attr in ('audition_pending', 'audition_job'):
			job = getattr(self, attr, None)
			if job is not None:
				self.root.after_cancel(job)
				setattr(self, attr, None)

		if self.audition_pitch is not None and self.synth:
			self.synth.noteoff(16, self.audition_pitch)
		self.audition_pitch = None


	# ----------------------------------------------------
	# Note Audition
	# ----------------------------------------------------
	def audition(self, delay=0, pitch=None):
		self.cancel_audition()
		if self.is_playing() or not self.synth or len(self.selection) != 1:
			return

		n = self.notes[next(iter(self.selection))]
		pitch = n.pitch if pitch is None else pitch
		if not n.velocity or not 0 <= pitch <= 127:
			return

		def start():
			self.audition_pending = None
			self.synth.program_select(16, self.sfid, n.bank, n.program)
			apply_mix(self.synth, 16, mix_at(self.mix_lines[n.track], n.tick))
			ms = self.pitch_clock.ms(n.tick)
			started = time.monotonic()
			pm = self.pitch_maps[n.track]
			pm.apply(self.synth, 16, ms, True)

			self.synth.noteon(16, pitch, n.velocity)
			self.audition_pitch = pitch

			def pulse():
				elapsed = (time.monotonic() - started) * 1000
				if elapsed >= 220:
					self.cancel_audition()
					return
				pm.apply(self.synth, 16, ms + elapsed)
				self.audition_job = self.root.after(10, pulse)

			self.audition_job = self.root.after(10, pulse)

		if delay:
			self.audition_pending = self.root.after(delay, start)
		else:
			start()

	# help window
	def show_help(self):
		w = tk.Toplevel(self.root)
		w.title('Help')
		w.transient(self.root)
		text = """
            Space: stop/start playback
            Left Click: adds note to selection if on a note, otherwise
            moves playhead to the current cursor point.
            Shift-click or Shift-drag: add to selection
             
            N: toggle Selection / Edit Mode
            
            Selection Mode is for selecting notes/panning the track.
            Edit Mode is for adding new notes.
            
            Click a track number to select it. Drag to reorder.
            Right-click a track to insert after it or remove it (1–16 tracks).
            Ctrl+A: select current track
            Ctrl+C: copy selection with effects (Edit has Copy Notes Only)
            Ctrl+V: paste selection
            Ctrl+Z: undo action
            Ctrl+Y: redo action
            Ctrl+X: remove selection without replacing the clipboard
            Ctrl+S: export ROM
            Ctrl+L: load ROM
            File > Import MIDI: convert MIDI to editable CPS-3 tracks
            Ctrl+Wheel: zoom in/out
            Shift+Wheel: move selected notes by one tick
            Ctrl+Alt+Wheel: adjust selected note velocity by one
            Ctrl+Up / Down: transpose selected notes by an octave
            
            Up / Down: move note by 1 semitone
            Left / Right: move notes by snap increment

            Drag the right edge of a selected note to resize the whole selection.
            Right-click a selected note or controller point to remove the group.
            Drag a note by its body horizontally to change its position.
            Drag a note by its body vertically to change its pitch.

            Velocity menu sets the volume for each note.
            
            Pitch menu sets the pitch bending for each note.
            Add pitch bends by left-clicking on a line, and drag the point
            up or down to change bending amplitude.
            
            Vibrato menu sets the LFO rate and depth of a note.
            Add vibrato by left-clicking on a line, and drag the point
            up or down to change the amplitude of the value.

            Pan, Volume, Tremolo and Portamento are track-wide lanes.
            Click or drag points to set values and right-click to remove.
            Portamento is native data only and is not previewed.
            Right-click in Show Events to edit, insert, remove or move a command.
            Song Structure > Add Tempo Change uses the playhead.
            Double-click BPM text to edit.
            """
		ttk.Label(w, text=text, justify='left', padding=16).pack(fill='both', expand=True)
		ttk.Button(w, text='Close', command=w.destroy).pack(pady=8)

	def duration_target(self, index, duration, snap=False):
		n = self.notes[index]
		end = n.tick + max(0, min(65535, duration))

		# one voice per track
		limit = self.next_onsets.get(index, n.tick + 65535)
		if index and self.notes[index - 1].tick == n.tick:
			limit = n.tick
		if snap:
			edges = [v.tick for i, v in enumerate(self.notes) if i != index] + [v.tick + v.duration for i, v in enumerate(self.notes) if i != index]
			close = [t for t in edges if n.tick <= t <= limit and abs(t - end) * self.scale <= BEAT_SNAP_PX]
			if close:
				end = min(close, key=lambda t: abs(t - end))

		return max(0, min(65535, limit - n.tick, end - n.tick))

	def dragged_duration(self, index, original, delta):
		n = self.notes[index]
		step = NOTE_STEPS[self.duration_snap.get()]
		if not delta:
			return original

		end = n.tick + original
		limit = min(
			n.tick + 65535,
			self.next_onsets.get(index, n.tick + 65535),
			self.track_ends.get(int(self.track.get())) or self.song_end,
		)

		# allow shorter overlaps only
		limit = max(n.tick + 1, limit)
		raw = end + delta
		if delta > 0 and limit < end:
			return original
		if delta > 0 and limit >= end and (raw >= limit or abs(raw - limit) * self.scale <= BEAT_SNAP_PX):
			return limit - n.tick

		steps = math.floor(abs(delta) / step + 0.5)
		target = end + (steps * step if delta >= 0 else -steps * step)
		beat = self.beat_origin + max(0, round((raw - self.beat_origin) / BEAT_TICKS)) * BEAT_TICKS
		if n.tick < beat <= limit and abs(beat - raw) * self.scale <= BEAT_SNAP_PX:
			target = beat
		if target == end:
			return original

		return int(max(1, min(limit - n.tick, target - n.tick)))

	def dragged_start(self, index, delta):
		n = self.notes[index]
		if not delta or n.duration < 1:
			return n.tick

		end = n.tick + n.duration
		step = NOTE_STEPS[self.duration_snap.get()]
		previous_end = max((v.tick + max(1, v.duration) for v in self.notes[:index]), default=0)
		low = max(0, end - 65535, previous_end)
		high = end - 1
		if low > high or (delta < 0 and low > n.tick):
			return n.tick

		raw = n.tick + delta
		if delta < 0 and low <= n.tick and (raw <= low or abs(raw - low) * self.scale <= BEAT_SNAP_PX):
			return low

		steps = math.floor(abs(delta) / step + 0.5)
		target = n.tick + (steps * step if delta >= 0 else -steps * step)
		beat = self.beat_origin + max(0, round((raw - self.beat_origin) / BEAT_TICKS)) * BEAT_TICKS
		if low <= beat <= high and abs(beat - raw) * self.scale <= BEAT_SNAP_PX:
			target = beat
		if target == n.tick:
			return n.tick

		return int(max(low, min(high, target)))

	def safe(self, f):
		try:
			f()
		except Exception as e:
			messagebox.showerror('Khantabile', str(e))

	def snap_beat(self, tick, tol_px=BEAT_SNAP_PX):
		beat = self.beat_origin + max(0, round((tick - self.beat_origin) / BEAT_TICKS)) * BEAT_TICKS
		return int(beat) if abs(beat - tick) * self.scale <= tol_px else int(round(tick))

	def beat_delta(self, delta):
		if not self.selection:
			return delta
		anchor = min(self.selection, key=lambda i: self.notes[i].tick)
		target = self.notes[anchor].tick + delta
		snapped = self.snap_beat(target)
		return delta + (snapped - target)


	# ----------------------------------------------------
	# ROM Library and Export
	# ----------------------------------------------------
	def startup(self):
		paths = self.read_library()
		sf_path = paths.get('sf2')

		# try the last export first if enabled
		candidates = ([self.latest_rom_path] if self.load_latest.get() else []) + [self.manual_rom_path]
		for rom_path in dict.fromkeys(p for p in candidates if p):
			try:
				if self.install_rom(rom_path):
					break
			except Exception as e:
				messagebox.showwarning(
					'Load ROM',
					f'The saved HFTF ROM could not be opened.\n{e}',
					parent=self.root,
				)

		if self.lib_rom is None:
			self.safe(self.load_rom)
		if sf_path:
			try:
				self.install_sf(sf_path)
			except InvalidHFTFSoundFont as e:
				messagebox.showerror('Load Soundfont', str(e), parent=self.root)
			except Exception as e:
				messagebox.showwarning(
					'Load Soundfont',
					f'The saved SoundFont could not be opened.\n{e}\nChoose a different one.',
					parent=self.root,
				)

		if self.lib_sf is None:
			self.safe(self.load_soundfont)
		self.save_settings()
		self.canvas.focus_set()

	def read_settings(self):
		try:
			data = json.loads(self.settings_path.read_text(encoding='utf8'))
			if isinstance(data, dict):
				return data
		except (OSError, ValueError):
			pass

		return {}

	def read_library(self):
		return {key: str((PROJECT_DIR / value).resolve()) for key, value in self.read_settings().items() if key in ('rom', 'latest_export_rom', 'sf2') and isinstance(value, str) and value}

	def read_dirs(self):
		dirs = self.read_settings().get('dialog_dirs', {})
		if not isinstance(dirs, dict):
			return {}

		return {key: str((PROJECT_DIR / value).resolve()) for key, value in dirs.items() if key in DIALOG_DEFAULTS and isinstance(value, str) and value}

	def dialog_dir(self, key):
		path = Path(self.dialog_dirs.get(key, DIALOG_DEFAULTS[key]))
		return str(path if path.is_dir() else DIALOG_DEFAULTS[key])

	def choose_file(self, key, save=False, **options):
		ask = filedialog.asksaveasfilename if save else filedialog.askopenfilename
		return ask(parent=self.root, initialdir=self.dialog_dir(key), **options)

	def remember_dir(self, key, path):
		self.dialog_dirs[key] = str(Path(path).resolve().parent)
		self.save_settings()

	def portable_path(self, value):
		if not value:
			return None
		path = Path(value).resolve()
		try:
			return path.relative_to(PROJECT_DIR).as_posix()
		except ValueError:
			return str(path)

	def save_settings(self):
		paths = {'rom': self.portable_path(self.manual_rom_path),
			'latest_export_rom': self.portable_path(self.latest_rom_path),
			'follow_cursor': bool(self.follow.get()),
			'loop_playback': bool(self.looping.get()),
			'load_latest_saved_rom': bool(self.load_latest.get()),
			'gray_ghost_notes': bool(self.gray_ghosts.get()),
			'sf2': self.portable_path(self.lib_sf if self.lib_sf is not None else self.read_library().get('sf2')),
			'dialog_dirs': {key: self.portable_path(value) for key, value in self.dialog_dirs.items()}}
			
		# write a temp file so settings dont get cut off
		temp = self.settings_path.with_suffix('.tmp')
		try:
			self.settings_path.parent.mkdir(parents=True, exist_ok=True)
			temp.write_text(json.dumps(paths, indent='\t'), encoding='utf8')
			temp.replace(self.settings_path)
		except OSError as e:
			self.status.set('Library is available, but preferences could not be saved: ' + str(e))

	def install_rom(self, path):
		rom = Rom(path)
		song = self.rom_song if self.rom_song in MUSIC_IDS else 0
		s = check_sequence(rom.song_bytes(song), trim_padding=True)
		if not self.confirm_replace():
			return False

		self.lib_rom = rom
		if rom.is_clean_clone:
			self.clean_rom = rom
			self.clean_rom_path = str(rom.path)
			self.save_baselines()

		self.theme.configure(values=[rom.label(i) for i in MUSIC_IDS], state='readonly')
		self.install_seq(s, rom.path, song)
		self.status.set('')
		self.update_playhead(self.playhead)
		return True

	def load_rom(self):
		path = self.choose_file(
			'load_rom',
			title='Open jojobanr1.zip',
			filetypes=[('ROM ZIP', '*.zip')],
			initialfile='jojobanr1.zip',
		)

		if path and self.install_rom(path):
			self.manual_rom_path = str(self.lib_rom.path)
			self.latest_rom_path = None
			self.remember_dir('load_rom', path)

	def install_sf(self, path):
		path = str(Path(path).resolve())
		self.sf(path)
		self.lib_sf = path

	def load_soundfont(self):
		path = self.choose_file('load_soundfont', title='Open Soundfont', filetypes=[('SoundFont', '*.sf2')])
		if path:
			self.install_sf(path)
			self.remember_dir('load_soundfont', path)

	def choose_theme(self, e=None):
		index = self.theme.current()
		if index < 0:
			return

		song = MUSIC_IDS[index]
		previous = self.lib_rom.label(self.rom_song) if self.rom_song is not None else ''

		try:
			if song == self.rom_song or not self.confirm_replace():
				return
			self.load_rom_song(song)
		except Exception as exc:
			messagebox.showerror('Khantabile', str(exc))
		finally:
			self.theme.set(self.lib_rom.label(self.rom_song) if self.rom_song is not None else previous)
			self.canvas.focus_set()

	def is_dirty(self):
		return self.seq is not None and self.saved_bytes is not None and self.seq.bytes() != self.saved_bytes

	def update_title(self):
		title = 'Khantabile'
		if self.seq is not None:
			if self.rom_song is not None and self.lib_rom is not None:
				label = self.lib_rom.label(self.rom_song)
			else:
				label = Path(self.path).name

			marker = '*' if self.is_dirty() else ''
			title += f' ({label}{marker})'

		if self.root.title() != title:
			self.root.title(title)

	def confirm_replace(self):
		return (not self.is_dirty() or messagebox.askyesno(
			'Discard Edits?',
			'The current song has unsaved changes. Load another song anyway?',
		))

	def install_seq(self, s, p, song=None):
		self.allow_reloc.set(False)
		self.stop()
		self.set_metro(False)
		self.playhead = 0.
		self.seq = s
		self.seq_size = len(s.data)
		self.muted.clear()

		self.vol_refs.clear()
		self.close_mixer()
		self.path = str(p)
		self.rom_song = song
		self.src_rom = self.lib_rom if song is not None else None
		self.saved_bytes = s.bytes()
		self.check_bytes = None

		self.history = []
		self.redo_stack = []
		self.hist_limits = {}
		self.track_history_states = {}
		# keep the clipboard across songs and tracks
		self.track_ends = preview_ends(s)
		self.track['values'] = list(s.pointers)
		self.track.current(0)

		self.refresh(reset_view=True)
		self.theme.set(self.lib_rom.label(song) if song is not None else '')

	def load_rom_song(self, song):
		s = check_sequence(self.lib_rom.song_bytes(song), trim_padding=True)
		self.install_seq(s, self.lib_rom.path, song)
		if self.lib_sf and (not self.synth or getattr(self, 'sf_path', None) != str(self.lib_sf)):
			self.sf(self.lib_sf)
		self.status.set('')
		self.update_playhead(self.playhead)

	def load_song(self):
		if self.open() and not self.synth and self.lib_sf:
			self.sf(self.lib_sf)
		self.canvas.focus_set()

	def open(self):
		p = self.choose_file('load_sequence', title='Open raw CPS-3 sequence', filetypes=SEQ_TYPES)
		if not p:
			return False

		data = Path(p).read_bytes()
		validate(data).require()
		s = Sequence(data)
		if not self.confirm_replace():
			return False

		self.install_seq(s, p, self.rom_song)
		self.remember_dir('load_sequence', p)
		return True

	def import_midi(self):
		if self.is_playing():
			messagebox.showinfo('Import MIDI', 'Stop playback before importing a MIDI.', parent=self.root)
			return
		path = self.choose_file('import_midi', title='Import standard MIDI', filetypes=MIDI_TYPES)
		if not path:
			return

		midi = read_midi(path)
		header = self.seq.data[0] if self.seq is not None else 0
		result = MidiImportDialog(self.root, midi, Path(path).name, header, self.seq is not None).result
		if result is None:
			return

		candidate, count, stats = result
		ends = preview_ends(candidate)
		if self.seq is None:
			self.install_seq(candidate, path)
			# converted MIDI hasnt been saved as a sequence yet
			self.saved_bytes = b''
			self.update_title()
		else:
			old = self.seq.bytes()
			mixer_open = self.mixer_window is not None
			self.track_history_states[old] = (int(self.track.get()), set(self.muted))
			self.close_mixer()
			self.seq = candidate
			self.record_edit(old)
			self.track_ends = ends
			self.muted.clear()
			self.vol_refs.clear()
			self.track['values'] = list(candidate.pointers)
			self.track.current(0)
			self.track_history_states[candidate.bytes()] = (1, set())
			self.set_metro(False)
			self.playhead = 0.
			self.refresh(reset_view=True)
			if mixer_open:
				self.mixer()

		self.remember_dir('import_midi', path)
		self.status.set(f'MIDI imported: {count:,} notes | {len(candidate.pointers)} tracks | {len(candidate.data):,} native bytes')
		self.canvas.focus_set()

	def export_rom(self):
		if not self.seq:
			raise ValueError('Oops. Load a native sequence first')
		self.stop(keep_pos=True)
		rom = self.src_rom

		if self.rom_song is None or rom is None:
			p = self.choose_file(
				'export_donor',
				title='Open jojobanr1.zip',
				initialfile='jojobanr1.zip',
				filetypes=[('ROM ZIP', '*.zip')],
			)
			if not p:
				return

			rom = Rom(p)
			self.remember_dir('export_donor', p)
			m = re.search(r'(?:seq|song|theme)[ _-]*(\d+)', Path(self.path).name, re.I)
			song = simpledialog.askinteger(
				'Native song ID',
				'Which song ID should be replaced?',
				initialvalue=int(m.group(1)) if m else 20,
				minvalue=0,
				maxvalue=79,
			)
			if song is None:
				return
		else:
			song = self.rom_song

		if not rom.is_fightcade:
			p = self.choose_file(
				'export_donor',
				title='Open jojobanr1.zip',
				initialfile='jojobanr1.zip',
				filetypes=[('ROM ZIP', '*.zip')],
			)
			if not p:
				return

			target = Rom(p)
			if not target.is_fightcade:
				raise ValueError('Oops. Select jojobanr1.zip, not jojoba.zip.')
			if rom.song_bytes(song) != target.song_bytes(song):
				raise ValueError('Oops. Source and target original sequences differ. Load the song from the clean ROM first.')

			rom = target
			self.remember_dir('export_donor', p)

		data = self.seq.bytes()
		if song not in MUSIC_IDS:
			raise ValueError('Oops. Only indexed music themes may be exported.')

		report = self.validation_report(data, rom, song)
		if report.errors:
			self.show_report(rom, song, report)
			return
		rom.check_donor()
		capacity = rom.ends[song] - rom.pointers[song]
		relocate = len(data) > capacity

		if relocate and not self.allow_reloc.get():
			self.show_report(rom, song)
			raise ValueError(f'Oops. Sequence exceeds its original slot by {len(data) - capacity:,} bytes. Standard Export is blocked. Experimental relocation must be explicitly enabled in Edit > Validate Song.')
		if relocate:
			if not messagebox.askyesno('Experimental Relocation',
				'This padding method is experimental and may not work in game. Test offline beforehand. Continue?',
				parent=self.root, default='no', icon='warning'):
				return

		plan = rom.plan(song, data, reloc_ok=relocate)
		if not self.show_report(rom, song, report, plan):
			return

		p = self.choose_file(
			'export_rom',
			save=True,
			title='Save modified ROM ZIP',
			initialfile="jojobanr1.zip",
			defaultextension='.zip',
			filetypes=[('ROM ZIP', '*.zip')],
		)
		if not p:
			return
		if self.seq.bytes() != data:
			raise ValueError('Oops. Sequence changed after validation. Run File > Export ROM again.')
		if Path(p).name.lower() != "jojobanr1.zip":
			raise ValueError('Oops. Save as jojobanr1.zip for testing.')

		self.status.set('Writing and verifying modified ROM...')
		self.root.update_idletasks()
		out = rom.write(plan, p)
		
		# use the new ROM but keep our edits and history
		updated = Rom(out)
		self.lib_rom = self.src_rom = updated
		self.rom_song = song
		self.path = str(updated.path)
		self.theme.configure(values=[updated.label(i) for i in MUSIC_IDS], state='readonly')
		self.theme.set(updated.label(song))
		self.saved_bytes = data

		self.allow_reloc.set(False)
		self.latest_rom_path = str(updated.path)
		self.remember_dir('export_rom', out)
		self.update_title()
		self.update_cap()
		self.check_bytes = None
		self.queue_check()

		self.status.set(f'ROM Readback Verified: {out}')
		messagebox.showinfo('ROM Exported', f'All checks passed.\n{out}')


	# ----------------------------------------------------
	# Capacity and Validation
	# ----------------------------------------------------
	def update_cap(self):
		capacity = None
		if self.seq and self.src_rom is not None and self.rom_song is not None:
			capacity = self.src_rom.ends[self.rom_song] - self.src_rom.pointers[self.rom_song]
		size = len(self.seq.data) if self.seq else 0
		key = (size, capacity)
		if key == self.cap_key:
			return

		self.cap_key = key
		if capacity is None:
			self.cap_var.set(f'Sequence Capacity: {size:,} Bytes / No ROM Slot')
			self.cap_bar['value'] = 0
			self.cap_label.configure(foreground='')
			return

		remaining = capacity - size
		self.cap_bar['value'] = min(100, 100 * size / capacity)
		
		# show capacity w/color
		if remaining < 0:
			status = f'{-remaining:,} Bytes Over Capacity - Unable to Standard Export'
			color = '#b32222'
		elif size >= capacity * 0.9:
			status = f'{remaining:,} Bytes Remaining'
			color = '#9a6200'
		else:
			status = f'{remaining:,} Bytes Remaining'
			color = '#176a39'

		self.cap_label.configure(foreground=color)
		self.cap_var.set(f'Sequence Capacity: {size:,} / {capacity:,} Bytes | {status}')

	# keep the clean reference even after exporting a mod
	def read_baselines(self):
		try:
			data = json.loads(self.baseline_path.read_text(encoding='utf8'))
			if data.get('version') == 1 and data.get('profile') == list(CLEAN_CLONE_SHA):
				songs = data.get('songs', {})
				if isinstance(songs, dict):
					cache = {k: v for k, v in songs.items() if k in {str(i) for i in MUSIC_IDS}
							and isinstance(v, list) and all(isinstance(x, str) and re.fullmatch(r'[0-9a-f]{64}', x) for x in v)}
					path = data.get('clean_rom')
					return cache, str((PROJECT_DIR / path).resolve()) if isinstance(path, str) and path else None
		except (OSError, ValueError, TypeError, AttributeError):
			pass

		return {}, None

	def save_baselines(self):
		data = {'version': 1, 'profile': list(CLEAN_CLONE_SHA), 'songs': self.baseline_cache,
				'clean_rom': self.portable_path(self.clean_rom_path)}
		temp = self.baseline_path.with_suffix('.tmp')

		try:
			temp.parent.mkdir(parents=True, exist_ok=True)
			temp.write_text(json.dumps(data, indent='\t'), encoding='utf8')
			temp.replace(self.baseline_path)
		except OSError:
			pass

	def original_findings(self, rom, song):
		if rom is None or song not in MUSIC_IDS or not rom.is_fightcade:
			return None
		key = str(song)
		if rom.is_clean_clone:
			self.clean_rom = rom
			if self.clean_rom_path != str(rom.path):
				self.clean_rom_path = str(rom.path)
				self.save_baselines()

		if key in self.baseline_cache:
			return frozenset(self.baseline_cache[key])
		if self.clean_rom is None:
			# latest saved ROM may be a mod while the manual one is clean
			for path in dict.fromkeys(p for p in (self.clean_rom_path, self.manual_rom_path) if p):
				path = str(Path(path).resolve())
				if path in self.tried_clean_paths or path == str(rom.path):
					continue

				self.tried_clean_paths.add(path)
				try:
					candidate = Rom(path)
					if candidate.is_clean_clone:
						self.clean_rom = candidate
						self.clean_rom_path = path
						break
				except (OSError, ValueError):
					continue
				except Exception:
					# a broken reference should never prevent validation
					continue

		if self.clean_rom is None:
			return None

		# read the same song from the clean ROM, not the last saved sequence
		try:
			reference = check_sequence(self.clean_rom.song_bytes(song), trim_padding=True)
			baseline = validate(reference.bytes())
		except (ValueError, IndexError, OverflowError):
			return None

		keys = baseline.fingerprints()
		self.baseline_cache[key] = sorted(keys)
		self.save_baselines()
		return keys

	def validation_report(self, data, rom=None, song=None):
		if rom is None:
			rom, song = self.src_rom, self.rom_song
		return validate(data, self.original_findings(rom, song))

	def queue_check(self):
		data = self.seq.bytes() if self.seq else None
		if data == self.check_bytes:
			return

		self.check_bytes = data
		if self.check_job is not None:
			self.root.after_cancel(self.check_job)
		self.check_var.set('Sequence Check: Pending')
		self.check_job = self.root.after(250, lambda: self.check_loops(data))

	# show the worst result without treating notices as warnings
	def check_loops(self, data):
		self.check_job = None
		if not self.seq or self.seq.bytes() != data:
			return

		report = self.validation_report(data)
		if report.errors:
			status, color = f'{len(report.errors)} Blocking Error(s)', '#b32222'
		elif report.warnings:
			status, color = f'{len(report.warnings)} Warning(s)', '#9a6200'
		elif report.notices:
			status, color = f'{len(report.notices)} Notice(s)', '#245d9a'
		elif report.original_behavior:
			status, color = 'Valid - Original Game Behavior', '#176a39'
		else:
			status, color = 'Passed', '#176a39'

		self.check_var.set('Sequence Check: ' + status)
		self.loop_check_label.configure(foreground=color)

	# validating protocol
	def show_report(self, rom=None, song=None, report=None, plan=None):
		if self.seq is None:
			messagebox.showinfo('Validate Song', 'Load a sequence first.', parent=self.root)
			return False
		if rom is None:
			rom = self.src_rom
			song = self.rom_song

		report = report or self.validation_report(self.seq.bytes(), rom, song)
		w = tk.Toplevel(self.root)
		w.title('ROM Export Safety Check' if plan else 'Validate Song')
		w.transient(self.root)
		w.geometry('850x620')
		w.minsize(580, 380)
		errors = list(report.errors)

		warnings = list(report.warnings)
		notices = list(report.notices)
		original = list(report.original_behavior)
		size = len(self.seq.data)
		info = [f'Native Sequence: {size:,} Bytes']
		reference = self.original_findings(rom, song)
		info.append('Reference: Verified clean HFTF ROM' if reference is not None else
					'Reference: No verified original available. Findings are classified without comparison.')

		if rom is not None and song is not None:
			info.append(rom.label(song))
			capacity = rom.ends[song] - rom.pointers[song]
			info.append(f'Original Slot: {capacity:,} Bytes')

			if size > capacity:
				detail = f'{size - capacity:,} Bytes Over Capacity - Standard Export unavailable.'
				if plan and plan.mode == 'experimental relocation':
					warnings.insert(0, detail + ' Experimental relocation selected.')
				elif self.allow_reloc.get():
					warnings.insert(0, detail + ' Experimental relocation still requires verification.')
				else:
					errors.insert(0, detail + ' Experimental relocation is not enabled.')

			try:
				rom.check_donor()
				info.append('ROM and Expected CRC Checks Passed!')
			except ValueError as exc:
				if plan or rom.is_fightcade:
					errors.insert(0, str(exc))
				else:
					notices.insert(0, str(exc) + ' A compatible export ROM is required.')
		else:
			notices.insert(0, "No ROM path selected. Byte capacity can't be checked.")

		if plan:
			info.append(f'Export Mode: {plan.mode} | Address: 0x{plan.new_address:X}')
		ttk.Label(w, text='\n'.join(info), padding=10, justify='left').pack(anchor='w')
		summary = ttk.Frame(w)
		summary.pack(anchor='w', padx=10)
		groups = [('Blocking Error', errors, '#b32222'), ('Warning', warnings, '#9a6200'),
					('Notice', notices, '#245d9a'), ('Original Game Behavior', original, '#176a39')]

		for label, lines, color in groups:
			ttk.Label(summary, text=f'{len(lines)} {label}' + ('(s)' if label != 'Original Game Behavior' else ''),
						foreground=color if lines else '#777777').pack(side='left', padx=(0, 15))
		cols = ('track', 'loop', 'notes', 'state')
		track_frame = ttk.Frame(w)
		track_frame.pack(fill='x', padx=10, pady=6)
		table = ttk.Treeview(track_frame, columns=cols, show='headings', height=7)
		track_scroll = ttk.Scrollbar(track_frame, command=table.yview)
		track_scroll.pack(side='right', fill='y')

		table.configure(yscrollcommand=track_scroll.set)
		for col, label, width in zip(
			cols,
			('Track', 'Native Loop Range', 'Notes in Loop', 'Loop State'),
			(65, 180, 120, 230),
		):
			table.heading(col, text=label)
			table.column(col, width=width, anchor='center')

		for tr in report.tracks:
			bounds = f'{tr.loop[0]:,} - {tr.loop[1]:,}' if tr.loop else 'Finite'
			table.insert(
				'',
				'end',
				values=(
					tr.track,
					bounds,
					tr.loop_notes if tr.loop else '-',
					', '.join(tr.state_diffs) or 'Stable at Notes',
				),
			)

		table.pack(side='left', fill='x', expand=True)
		frame = ttk.Frame(w)
		frame.pack(fill='both', expand=True, padx=10, pady=4)
		text = tk.Text(frame, wrap='word', height=6)
		scroll = ttk.Scrollbar(frame, command=text.yview)
		text.configure(yscrollcommand=scroll.set)
		scroll.pack(side='right', fill='y')

		text.pack(side='left', fill='both', expand=True)
		for label, lines, color in groups:
			if not lines:
				continue
			tag = label.replace(' ', '_')
			text.tag_configure(tag, foreground=color, font=('TkDefaultFont', 10, 'bold'))
			text.insert('end', ('Valid - ' if label == 'Original Game Behavior' else '') + label + '\n', tag)

			for line in lines:
				text.insert('end', '  ' + line + '\n')
			text.insert('end', '\n')

		if not errors and not warnings:
			text.insert('end', 'Native structural checks passed. Notices and original behavior do not block export.')
		text.configure(state='disabled')
		footer = ttk.Frame(w)
		footer.pack(fill='x', padx=10, pady=8)
		decision = [False]

		def accept():
			if errors:
				return
			if warnings and not messagebox.askyesno(
				'Export With Warnings',
				'Continue with the listed warnings? Test the mod offline.',
				parent=w,
				default='no',
				icon='warning',
			):
				return

			decision[0] = True
			w.destroy()

		ttk.Button(footer, text='Cancel' if plan else 'Close', command=w.destroy).pack(side='right', padx=4)
		if plan:
			ttk.Button(
				footer,
				text='Export ROM',
				command=accept,
				state='disabled' if errors else 'normal',
			).pack(
				side='right',
				padx=4,
			)
		else:
			def sync():
				w.destroy()
				self.safe(self.sync_loops)

			ttk.Button(
				footer,
				text='Synchronize Loops',
				command=sync,
				state='disabled' if report.errors or self.is_playing() else 'normal',
			).pack(
				side='right',
				padx=4,
			)
			ttk.Checkbutton(
				footer,
				text='Enable Experimental Relocation',
				variable=self.allow_reloc,
			).pack(side='left')

		w.grab_set()
		self.root.wait_window(w)
		return decision[0]

	# show discarded notes before applying loop repair
	def sync_loops(self):
		if not self.seq or self.is_playing():
			raise ValueError('Oops. Stop playback and load a sequence before synchronizing loops.')
		report = validate(self.seq.bytes()).require()
		proposed = report.suggest_loop() or (0, max(1, min(MAX_TICKS, self.song_end)))
		start = simpledialog.askinteger(
			'Synchronize Loops',
			'Common Loop Start (ticks):',
			initialvalue=proposed[0],
			minvalue=0,
			maxvalue=MAX_TICKS - 1,
			parent=self.root,
		)
		if start is None:
			return

		end = simpledialog.askinteger(
			'Synchronize Loops',
			'Common Loop End (ticks):',
			initialvalue=max(start + 1, proposed[1]),
			minvalue=start + 1,
			maxvalue=MAX_TICKS,
			parent=self.root,
		)
		if end is None:
			return

		include_finite = False
		if any(t.loop is None for t in report.tracks):
			include_finite = messagebox.askyesno(
				'Finite Tracks',
				'Include one-shot tracks in the new loop? Choose No to leave them unchanged.',
				default='no',
				parent=self.root,
			)

		candidate, changed, clipped, removed = synchronize(self.seq, start, end, include_finite)
		if not changed:
			messagebox.showinfo(
				'Synchronize Loops',
				'No tracks need repair for those boundaries.',
				parent=self.root,
			)
			return

		detail = (f"Common Loop: {start:,} - {end:,}\nTracks To Rebuild: {', '.join(map(str, changed))}\nNotes Beyond New End (old arrangement): {removed:,}\nNotes Shortened At Boundaries: {clipped:,}\nNative Size: {len(self.seq.data):,} > {len(candidate.data):,} Bytes\n\nLater notes in rebuilt tracks will be replaced by the repeat. Continue? This action can be undone.")
		if not messagebox.askyesno(
			'Confirm Loop Synchronization',
			detail,
			parent=self.root,
			default='no',
			icon='warning',
		):
			return

		old = self.seq.bytes()
		self.seq = candidate
		self.record_edit(old)
		self.track_ends = preview_ends(candidate)
		self.vol_refs.clear()
		self.refresh()
		self.status.set('Loops Synchronized')


	# ----------------------------------------------------
	# Piano Roll and Note Editing
	# ----------------------------------------------------
	def refresh(self, reset_view=False, selected=None, sel_idx=None, selection=None, keep_play=False):
		self.update_title()
		if not self.seq:
			return

		if not self.track_ends:
			self.track_ends = preview_ends(self.seq)
		if keep_play:
			self.halt_audio()
		else:
			self.stop()

		self.drag = None
		self.box = None
		self.pan = None
		self.scrub = None
		self.background = None
		self.bend_drag = None
		self.bend_pick = None

		self.bend_sel.clear()
		self.bend_group.clear()
		self.lane_box = None
		self.lane_drag_base = None
		self.vel_drag = None
		self.canvas.configure(cursor="")
		self.selected = selected

		self.sel_idx = sel_idx
		c = self.canvas
		xv = c.xview()[0]
		yv = c.yview()[0]
		tracks = list(self.seq.pointers)
		self.track['values'] = tracks

		if self.track.get() not in {str(t) for t in tracks}:
			self.track.current(0)
		self.draw_track_strip()
		active = int(self.track.get())
		timelines = {t: self.seq.timeline(t, until_tick=self.track_ends.get(t)) for t in self.seq.pointers}
		self.notes, self.events = timelines[active]
		self.vib_ctrls = {}

		for opcode in (0xc5, 0xe1):
			points = [(tick, event.value) for tick, event in self.events if event.raw[0] == opcode]
			self.vib_ctrls[opcode] = ([tick for tick, _ in points], [value for _, value in points])
		self.inst_states = inst_sections(self.events)
		self.inst_ctx = None
		limit = self.track_ends.get(active)
		bounds = loop_bounds(self.seq.timeline(active)[1])
		extended = self.seq.timeline(
			active,
			until_tick=limit + (bounds[1] - bounds[0] if bounds else 1) if limit is not None else None,
		)[0]

		self.next_onsets = {i: extended[i + 1].tick for i in range(min(len(self.notes), len(extended) - 1))}
		self.all_notes = [n for notes, _ in timelines.values() for n in notes]
		self.beat_origin = min((n.tick for n in self.all_notes), default=0)
		self.mix_lines = {t: mix_events(events) for t, (_, events) in timelines.items()}
		self.pitch_clock = TempoMap(tempo_events(timelines))
		self.pitch_maps = {t: PitchMap(events, self.pitch_clock) for t, (_, events) in timelines.items()}
		self.loop_markers = loop_bounds(self.seq.timeline(active)[1])

		self.song_end = max([n.tick + max(1, n.duration) for n in self.all_notes] + [events[-1][0] for _, events in timelines.values() if events] + [v for v in self.track_ends.values() if v is not None] + [0])
		self.playhead = min(self.playhead, self.song_end)
		c.delete('all')
		self.note_items = {}
		self.note_edges = {}
		self.item_indices = {}
		self.roll_items = {}
		self.marker_labels = []

		self.pitch_labels = []
		indices = {id(n): i for i, n in enumerate(self.notes)}
		
		# use the full MIDI pitch range
		lo = 0
		hi = 127
		self.lo = lo
		self.hi = hi
		scale = self.scale
		h = self.row_height
		end = max(self.song_end, 192)

		width = 65 + end * scale + 40
		for p in range(lo, hi + 1):
			y = (hi - p) * h
			c.create_rectangle(
				0,
				y,
				width,
				y + h,
				fill=self.roll_color(p),
				outline='',
				tags=('roll_dark' if p % 12 in (1, 3, 6, 8, 10) else 'roll_light',),
			)

		for t in range(self.beat_origin % BEAT_TICKS, end + BEAT_TICKS * 4, BEAT_TICKS):
			c.create_line(
				65 + t * scale,
				0,
				65 + t * scale,
				(hi - lo + 1) * h,
				fill='#d0d0d0' if (t - self.beat_origin) % (BEAT_TICKS * 4) == 0 else '#858585',
				width=2 if (t - self.beat_origin) % (BEAT_TICKS * 4) == 0 else 1,
				tags='roll_grid',
			)
			
		# draw the active track on top
		for n in sorted(self.all_notes, key=lambda n: n.track == active):
			y = (hi - n.pitch) * h
			editable = n.track == active
			x1 = 65 + n.tick * scale
			x2 = 65 + n.tick * scale + display_width(n.duration, scale)
			ghost = not editable and self.gray_ghosts.get()
			fill = '#777777' if ghost else self.track_fill(n.track, editable)
			accent = '#999999' if ghost else self.track_fill(n.track, True)
			outline = '#e4fff9' if editable and indices[id(n)] == sel_idx else '#17282b'

			item = c.create_rectangle(x1, y + 2, x2, y + h - 2, fill=fill, outline=outline)
			self.note_edges[item] = c.create_line(x2, y + 2, x2, y + h - 2, fill='#ffffff' if editable else accent, width=2)
			self.roll_items[item] = n
			if editable:
				self.note_items[item] = n
				self.item_indices[item] = indices[id(n)]

		for p in range(lo, hi + 1):
			y = (hi - p) * h
			bg = c.create_rectangle(
				0,
				y,
				65,
				y + h,
				fill=self.roll_color(p),
				outline='',
				tags=('pitch_gutter', 'roll_dark' if p % 12 in (1, 3, 6, 8, 10) else 'roll_light'),
			)
			label = c.create_text(
				5,
				y + h / 2,
				text=f'{["C","C#","D","D#","E","F","F#","G","G#","A","A#","B"][p%12]}{p//12-1}',
				anchor='w',
				fill='white',
				font=('TkDefaultFont', 9, 'bold'),
				tags='pitch_gutter',
			)
			self.pitch_labels.append((bg, label, y))

		c.configure(scrollregion=(0, 0, width, (hi - lo + 1) * h))
		if reset_view:
			c.xview_moveto(0)
			center = sorted(n.pitch for n in self.notes)[len(self.notes) // 2] if self.notes else 60
			c.yview_moveto(max(0, ((hi - center) * h - max(c.winfo_height(), 360) / 2) / ((hi - lo + 1) * h)))
		else:
			c.xview_moveto(xv)
			c.yview_moveto(yv)

		self.draw_snap_grid()
		self.draw_inst_marks()
		self.draw_tempo_marks(timelines)
		self.draw_transport()
		self.pos_pitch_labels()
		self.draw_vel()
		self.sync_mixer()
		self.sync_inst()

		if self.table is not None:
			self.fill_events(timelines)
		self.select_offset(
			self.notes[sel_idx].offset if sel_idx is not None else selected,
			sel_idx,
		)

		if selection is not None:
			self.set_selection(selection)
		self.status.set('')
		self.queue_check()

	def select_offset(self, offset, index=None):
		self.selected = offset
		self.sel_idx = index
		self.selection = {index} if index is not None else set()
		self.update_inst_text()

		for item, n in self.note_items.items():
			self.canvas.itemconfigure(
				item,
				outline='#e4fff9' if self.item_indices[item] == index else '#17282b',
			)

		self.sync_event_selection(offset, scroll=True)

	def pan_start(self, e):
		if not self.seq:
			return
		self.canvas.focus_set()
		self.pan = True
		self.canvas.scan_mark(int(e.x), int(e.y))
		self.canvas.configure(cursor='fleur')

	def pan_motion(self, e):
		if self.pan:
			self.canvas.scan_dragto(int(e.x), int(e.y), gain=1)

	def pan_end(self, e=None):
		self.pan = None
		self.canvas.configure(cursor='')

	def set_selection(self, indices):
		self.selection = {i for i in indices if 0 <= i < len(self.notes)}
		idx = min(self.selection) if self.selection else None
		self.sel_idx = idx
		self.selected = self.notes[idx].offset if idx is not None else None

		for item, i in self.item_indices.items():
			self.canvas.itemconfigure(
				item,
				outline='#fff5b0' if i in self.selection else '#17282b',
				width=2 if i in self.selection else 1,
			)

		self.sync_event_selection(self.selected)
		self.status.set(f'{len(self.selection)} Notes Selected - Track {self.track.get()}')
		self.draw_vel()
		self.update_inst_text()

	def select_all(self, e=None):
		if self.seq:
			self.cancel_audition()
			self.set_selection(range(len(self.notes)))
		return 'break'

	def toggle_ghosts(self):
		self.save_settings()
		if self.seq:
			running = self.is_playing()
			self.refresh(selection=set(self.selection), keep_play=running)
			if running:
				self.play(resume=True)

	def wheel_direction(self, e):
		return 1 if getattr(e, 'delta', 0) > 0 or getattr(e, 'num', 0) == 4 else -1

	def tick_wheel(self, e):
		if self.seq and self.selection and not self.is_playing() and not self.drag and not self.box:
			self.move_selection(self.time_delta(self.wheel_direction(e), step=1))
		return 'break'

	def velocity_wheel(self, e):
		if self.seq and self.selection and not self.is_playing() and not self.drag and not self.box and not self.vel_drag and not self.bend_drag:
			direction = self.wheel_direction(e)
			self.commit({i: {'velocity': self.vel_value(i) + direction} for i in self.selection if 0 <= self.vel_value(i) + direction <= 63})
		return 'break'

	def octave_key(self, direction):
		if self.seq and self.selection and self.pitch_delta(direction * 12) == direction * 12:
			return self.transpose(direction * 12)
		return 'break'

	def snap_changed(self, e=None):
		self.canvas.delete('snap_preview')
		self.draw_snap_grid()
		self.canvas.focus_set()

	def draw_snap_grid(self):
		if not self.seq or not hasattr(self, 'hi'):
			return
		c = self.canvas
		c.delete('snap_grid')
		if not c.find_withtag('roll_grid'):
			return
		step = NOTE_STEPS[self.duration_snap.get()]
		# skip tiny divisions until zoomed in
		if step * self.scale < 5:
			return
		lo = max(0, (c.canvasx(0) - 65) / self.scale)
		hi = min(max(self.song_end, 192), (c.canvasx(c.winfo_width()) - 65) / self.scale + step)
		first = self.beat_origin + math.ceil((lo - self.beat_origin) / step) * step
		for tick in range(first, int(hi) + 1, step):
			if (tick - self.beat_origin) % BEAT_TICKS:
				x = 65 + tick * self.scale
				c.create_line(x, 0, x, 128 * self.row_height, fill='#707070', tags='snap_grid')
		c.tag_lower('snap_grid', 'roll_grid')

	def snap_hover(self, e):
		c = self.canvas
		c.delete('snap_preview')
		if not self.seq or self.is_playing() or self.drag or self.box or self.pan or self.mode.get() != 'Edit Mode' or e.x < 65 or self.hit(e):
			return
		step = NOTE_STEPS[self.duration_snap.get()]
		tick = self.snap_note_tick(c.canvasx(e.x))
		y = int(c.canvasy(e.y) // self.row_height) * self.row_height
		x = 65 + tick * self.scale
		c.create_rectangle(x, y + 2, x + display_width(step, self.scale), y + self.row_height - 2,
			outline=self.track_fill(int(self.track.get()), True), dash=(3, 2), width=2, tags='snap_preview')
		c.tag_raise('pitch_gutter')

	def snap_note_tick(self, x):
		step = NOTE_STEPS[self.duration_snap.get()]
		return max(0, self.beat_origin + round(((x - 65) / self.scale - self.beat_origin) / step) * step)

	def show_snap_line(self, tick):
		c = self.canvas
		c.delete('snap_preview')
		x = 65 + tick * self.scale
		c.create_line(x, 0, x, 128 * self.row_height, fill='#fff5b0', dash=(3, 3), tags='snap_preview')
		c.tag_raise('pitch_gutter')

	def commit(self, edits):
		if self.is_playing():
			return None
		if not edits:
			return

		old = self.seq.bytes()
		selected = set(self.selection)
		edits = {i: dict(v) for i, v in edits.items()}
		for i, v in edits.items():
			if 'duration' in v and v['duration'] != self.notes[i].duration:
				v['duration'] = self.duration_target(i, v['duration'])

		try:
			self.seq.edit_copies(
				int(self.track.get()),
				edits,
				until_tick=self.track_ends.get(int(self.track.get())),
			)

			if self.seq.bytes() != old:
				self.record_edit(old)
		except Exception as exc:
			messagebox.showerror('Khantabile', str(exc))

		self.refresh(selection=selected)

	def pitch_delta(self, delta):
		lows = []
		highs = []
		for i in self.selection:
			n = self.notes[i]
			raw = self.seq.event(n.offset).value
			lows.append(max(-raw, -n.pitch))
			highs.append(min(127 - raw, 127 - n.pitch))

		return max(max(lows), min(min(highs), delta)) if lows else 0

	def transpose(self, delta):
		if self.is_playing():
			return 'break'
		if self.seq and self.selection and not self.drag and not self.box:
			delta = self.pitch_delta(delta)
			if delta:
				self.commit({i: {'pitch': self.seq.event(self.notes[i].offset).value + delta} for i in self.selection})
				self.audition()

		return 'break'

	def vertical_key(self, delta):
		if not self.seq or self.drag or self.box:
			return 'break'
		if self.selection:
			return self.transpose(delta)

		tracks = list(self.seq.pointers)
		idx = tracks.index(int(self.track.get()))
		self.track.current((idx - delta) % len(tracks))
		self.change_track()
		return 'break'

	def horizontal_key(self, direction):
		if self.is_playing():
			return 'break'
		if self.seq and self.selection and not self.drag and not self.box:
			self.move_selection(self.time_delta(direction * NOTE_STEPS[self.duration_snap.get()]))
		return 'break'

	def move_selection(self, delta):
		if self.is_playing():
			return False
		if not delta:
			return False

		add = [(
			n.tick + delta,
			n.pitch,
			n.duration,
			self.seq.event(n.offset).raw[0] & 63,
		) for i in sorted(self.selection) for n in [self.notes[i]]]

		return self.apply_splice(self.selection, add)

	def zoom(self, e):
		if not self.seq or self.drag or self.box:
			return 'break'
		c = self.canvas
		old = self.scale
		direction = 1 if getattr(e, 'delta', 0) > 0 or getattr(e, 'num', 0) == 4 else -1
		self.scale = max(.12, min(12, old * 1.25 ** direction))
		if self.scale == old:
			return 'break'

		tick = (c.canvasx(e.x) - 65) / old
		selected = set(self.selection)
		running = self.is_playing()
		self.refresh(selection=selected, keep_play=running)
		region = list(map(float, c.cget('scrollregion').split()))
		c.xview_moveto(max(0, (65 + tick * self.scale - e.x) / region[2]))

		if running:
			self.play(resume=True)
		return 'break'

	# show the destination mode
	def edit_menu_state(self):
		target = 'Edit Mode' if self.mode.get() == 'Selection Mode' else 'Selection Mode'
		self.edit_menu.entryconfigure(0, label=f'Toggle {target} (N)')

	def toggle_mode(self, e=None):
		self.mode.set('Edit Mode' if self.mode.get() == 'Selection Mode' else 'Selection Mode')
		self.edit_menu_state()
		self.update_mode_bg()
		self.canvas.focus_set()
		return 'break'

	def roll_color(self, pitch):
		dark = pitch % 12 in (1, 3, 6, 8, 10)
		if self.mode.get() == 'Edit Mode':
			return '#424953' if dark else '#5b616c'

		return '#454545' if dark else '#5f5f5f'

	def lane_color(self):
		return '#2e343e' if self.mode.get() == 'Edit Mode' else '#303030'

	def update_mode_bg(self):
		self.canvas.delete('snap_preview')
		self.canvas.configure(bg='#182635' if self.mode.get() == 'Edit Mode' else '#18212c')
		self.canvas.itemconfigure('roll_dark', fill=self.roll_color(1))
		self.canvas.itemconfigure('roll_light', fill=self.roll_color(0))
		self.vel_canvas.configure(bg=self.lane_color())
		self.draw_vel()

	def hit(self, e, all_tracks=False):
		if e.x < 65:
			return None
		x, y = self.canvas.canvasx(e.x), self.canvas.canvasy(e.y)
		items = self.roll_items if all_tracks else self.note_items
		return next((i for i in reversed(self.canvas.find_overlapping(x, y, x, y)) if i in items), None)

	def tick_at(self, e):
		return max(0, min(self.song_end, round((self.canvas.canvasx(e.x) - 65) / self.scale)))

	def snap_playhead(self, e):
		t = self.tick_at(e)
		edges = [v for n in self.notes for v in (n.tick, n.tick + n.duration)]
		if edges:
			near = min(edges, key=lambda v: abs(v - t))
			if abs(near - t) * self.scale <= 9:
				t = near

		return t

	def apply_splice(self, remove=(), additions=(), automation=()):
		if self.is_playing():
			return False
		old = self.seq.bytes()
		t = int(self.track.get())
		h = self.track_ends.get(t)

		try:
			candidate = Sequence(old)
			selected = candidate.splice_notes(t, remove, additions, h, automation)
			if automation:
				validate(candidate.bytes()).require()
			self.seq = candidate
		except ValueError as exc:
			self.status.set(str(exc))
			return False

		if self.seq.bytes() != old:
			self.record_edit(old)
		self.refresh(selection=selected)
		return True

	def delete_selected(self, e=None):
		if self.is_playing():
			return 'break'
		if self.seq and self.selection:
			self.apply_splice(self.selection)
		return 'break'

	def copy(self, e=None, with_effects=True):
		if self.seq and self.selection:
			notes = [self.notes[i] for i in sorted(self.selection)]
			origin = notes[0].tick
			self.clip_notes = [(
				n.tick - origin,
				n.pitch,
				n.duration,
				self.seq.event(n.offset).raw[0] & 63,
			) for n in notes]
			self.clip_controls = copy_note_controls(notes, self.events) if with_effects else []
			self.status.set(f'Copied {len(notes)} notes' + (' with effects' if with_effects else ''))

		return 'break'

	def cut(self, e=None):
		if self.is_playing():
			return 'break'
		if self.selection:
			self.delete_selected()

		return 'break'

	def paste(self, e=None):
		if self.is_playing():
			return 'break'
		if self.seq and self.clip_notes:
			t = round(self.playhead)
			self.apply_splice(additions=[(t + dt, p, d, v) for dt, p, d, v in self.clip_notes], automation=self.clip_controls)

		return 'break'

	def add_note(self, x, y):
		if self.is_playing():
			return None
		step = NOTE_STEPS[self.duration_snap.get()]
		tick = self.snap_note_tick(x)
		pitch = self.hi - int(y // self.row_height)
		if not 0 <= pitch <= 127:
			return

		previous = next((n for n in reversed(self.notes) if n.tick <= tick), None)
		vel = self.seq.event(previous.offset).raw[0] & 63 if previous else 48
		if self.apply_splice(additions=[(tick, pitch, step, vel)]):
			self.audition()

	def right_start(self, e):
		if not self.seq:
			return
		self.canvas.focus_set()
		item = self.hit(e)
		idx = self.item_indices[item] if item is not None else None

		if self.is_playing() and self.hit(e, all_tracks=True) is not None:
			self.right_action = None
			self.seek_click(e)
			return

		if e.x < 65:
			return
		self.right_action = (idx, e.x, e.y)
		self.pan_start(e)

	def right_motion(self, e):
		if self.right_action and max(abs(e.x - self.right_action[1]), abs(e.y - self.right_action[2])) >= 3:
			self.right_action = (None, self.right_action[1], self.right_action[2])
			self.pan_motion(e)

	def right_release(self, e):
		action = self.right_action
		self.right_action = None
		self.pan_end()
		if action and action[0] in self.selection and max(abs(e.x - action[1]), abs(e.y - action[2])) < 3:
			self.apply_splice(set(self.selection))

	def pick(self, e):
		if not self.seq:
			return
		self.canvas.focus_set()
		self.canvas.delete('snap_preview')
		self.drag = None
		self.pan_end()
		self.skip_release = False
		self.cancel_audition()

		self.scrub = None
		self.background = None
		x, y = self.canvas.canvasx(e.x), self.canvas.canvasy(e.y)
		shift = bool(getattr(e, 'state', 0) & 1)
		item = self.hit(e)
		if e.x < 65:
			return

		if self.box:
			self.canvas.delete(self.box['item'])
			self.box = None
		if not shift and self.marker_seek(e):
			return

		if shift:
			base = set(self.selection)
			if item is not None:
				base.add(self.item_indices[item])
			self.set_selection(base)
			self.box = {
				'x': x,
				'y': y,
				'base': base,
				'item': self.canvas.create_rectangle(x, y, x, y, outline='#fff5b0', width=2, dash=(3, 2)),
			}

			return 'break'

		if self.mode.get() == 'Edit Mode':
			self.seek(self.tick_at(e))
			if self.is_playing():
				return 'break'

		if self.is_playing() and self.hit(e, all_tracks=True) is not None:
			if item is not None:
				self.set_selection({self.item_indices[item]})
			else:
				self.set_selection(set())

			self.seek_click(e)
			return

		if item is None:
			self.set_selection(set())
			if self.mode.get() == 'Edit Mode' and not self.is_playing():
				self.add_note(x, y)
				return
			if abs(x - (65 + self.playhead * self.scale)) <= 6:
				self.scrub = self.job is not None
				self.halt_audio()
				self.update_playhead(self.snap_playhead(e))
				return

			self.background = (e.x, e.y, self.tick_at(e))
			self.pan_start(e)
			return

		n = self.note_items[item]
		index = self.item_indices[item]
		group = set(self.selection) if index in self.selection else {index}
		self.set_selection(group)
		x1, y1, x2, y2 = self.canvas.coords(item)
		edge = min(5, (x2 - x1) / 3)
		mode = 'start' if x <= x1 + edge else 'length' if x >= x2 - edge else 'body'

		if mode == 'start':
			self.set_selection({index})
		self.drag = {
			'index': index,
			'item': item,
			'x': x,
			'y': y,
			'target': 0,
			'mode': mode,
			'duration': n.duration,
			'coords': {it: self.canvas.coords(it) for it, i in self.item_indices.items() if i in self.selection},
			'durations': {},
		}

	def time_delta(self, delta, magnetic=False, step=None):
		if not self.selection or not delta:
			return 0
		step = step or NOTE_STEPS[self.duration_snap.get()]
		target = round(delta / step) * step
		low = -min(self.notes[i].tick for i in self.selection)
		high = 10 ** 9

		for i in self.selection:
			n = self.notes[i]
			end = n.tick + max(1, n.duration)
			if i and i - 1 not in self.selection:
				prev = self.notes[i - 1]
				low = max(low, prev.tick + max(1, prev.duration) - n.tick)

			if i + 1 not in self.selection:
				high = min(
					high,
					self.next_onsets.get(
						i,
						self.track_ends.get(int(self.track.get())) or self.song_end,
					) - end,
				)

		h = self.track_ends.get(int(self.track.get())) or self.song_end
		high = min(high, h - max(self.notes[i].tick + max(1, self.notes[i].duration) for i in self.selection))

		if magnetic:
		
			# try the note edge before snapping
			boundary = high if delta > 0 else low
			if boundary * delta >= 0 and (abs(delta) >= abs(boundary) or abs(delta - boundary) * self.scale <= BEAT_SNAP_PX):
				return int(boundary)

			anchor = self.notes[self.drag['index']].tick if self.drag else min(self.notes[i].tick for i in self.selection)
			raw = anchor + delta
			beat = self.beat_origin + max(0, round((raw - self.beat_origin) / BEAT_TICKS)) * BEAT_TICKS
			if abs(raw - beat) * self.scale <= BEAT_SNAP_PX:
				target = beat - anchor
				
			# clamp to the exact gap
			return int(max(0, min(target, high)) if target > 0 else min(0, max(target, low)))

		return int(max(0, min(target, math.floor(high / step) * step)) if target > 0 else min(0, max(target, math.ceil(low / step) * step)))

	def drag_motion(self, e):
		if self.scrub is not None:
			self.update_playhead(self.snap_playhead(e))
			return
		if self.pan:
			if self.background and max(abs(e.x - self.background[0]), abs(e.y - self.background[1])) < 4:
				return
			self.pan_motion(e)
			return

		x, y = self.canvas.canvasx(e.x), self.canvas.canvasy(e.y)
		if self.box:
			b = self.box
			x1, x2 = sorted((b['x'], x))
			y1, y2 = sorted((b['y'], y))
			self.canvas.coords(b['item'], x1, y1, x2, y2)
			hits = {self.item_indices[it] for it in self.canvas.find_overlapping(x1, y1, x2, y2) if it in self.item_indices} if max(x2 - x1, y2 - y1) >= 3 else set()
			self.set_selection(b['base'] | hits)

			return

		d = self.drag
		if not d or self.is_playing():
			return

		if d['mode'] == 'body' and max(abs(x - d['x']), abs(y - d['y'])) >= 4:
			d['mode'] = 'time' if abs(x - d['x']) > abs(y - d['y']) else 'pitch'
		if d['mode'] == 'length':
			delta = self.dragged_duration(
				d['index'],
				d['duration'],
				(x - d['x']) / self.scale,
			) - d['duration'] if abs(x - d['x']) >= 3 else 0
			if len(d['coords']) > 1 and abs(x - d['x']) >= 3:
				step = NOTE_STEPS[self.duration_snap.get()]
				raw_delta = (x - d['x']) / self.scale
				delta = math.floor(abs(raw_delta) / step + .5) * step * (1 if raw_delta > 0 else -1)
			d['durations'] = {}
			for it, (x1, y1, x2, y2) in d['coords'].items():
				i = self.item_indices[it]
				n = self.notes[i]
				limit = min(self.next_onsets.get(i, n.tick + 65535), self.track_ends.get(int(self.track.get())) or self.song_end) - n.tick
				duration = max(1, min(65535, limit, n.duration + delta)) if delta else n.duration
				if (delta > 0 and duration < n.duration) or (delta < 0 and duration > n.duration):
					duration = n.duration
				d['durations'][i] = duration
				self.canvas.coords(it, x1, y1, x1 + display_width(duration, self.scale), y2)
			self.show_snap_line(self.notes[d['index']].tick + d['durations'][d['index']])
			self.status.set(f"Duration: {d['durations'][d['index']]} ticks ({len(d['durations'])} selected)")
		elif d['mode'] == 'start':
			n = self.notes[d['index']]
			delta = self.dragged_start(
				d['index'],
				(x - d['x']) / self.scale,
			) - n.tick if abs(x - d['x']) >= 3 else 0
			x1, y1, x2, y2 = d['coords'][d['item']]
			self.canvas.coords(d['item'], x1 + delta * self.scale, y1, x2, y2)
			self.show_snap_line(n.tick + delta)
			self.status.set(f"Duration: {d['duration']-delta} ticks")
		elif d['mode'] == 'time':
			delta = self.time_delta((x - d['x']) / self.scale, magnetic=True)
			for it, (x1, y1, x2, y2) in d['coords'].items():
				self.canvas.coords(it, x1 + delta * self.scale, y1, x2 + delta * self.scale, y2)
			self.show_snap_line(self.notes[d['index']].tick + delta)
			self.status.set(f'{delta:+d} ticks')
		else:
			delta = self.pitch_delta(round((d['y'] - y) / self.row_height)) if d['mode'] == 'pitch' else 0
			for it, (x1, y1, x2, y2) in d['coords'].items():
				self.canvas.coords(it, x1, y1 - delta * self.row_height, x2, y2 - delta * self.row_height)

		if d['mode'] == 'pitch' and delta != d['target'] and len(self.selection) == 1:
			self.audition(pitch=self.notes[d['index']].pitch + delta)
		# keep the resize handles attached while dragging
		for it in d['coords']:
			x1, y1, x2, y2 = self.canvas.coords(it)
			self.canvas.coords(self.note_edges[it], x2, y1, x2, y2)
		d['target'] = delta

	def drag_release(self, e):
		if self.skip_release:
			self.skip_release = False
			return
		if self.is_playing() and self.scrub is None and not self.box and not self.pan:
			return

		if self.scrub is not None:
			running = self.scrub
			self.scrub = None
			self.update_playhead(self.snap_playhead(e))
			if running:
				self.play_origin = self.playhead
				self.play(resume=True)

			return

		if self.pan:
			b = self.background
			self.background = None
			self.pan_end()
			if b and max(abs(e.x - b[0]), abs(e.y - b[1])) < 4:
				self.seek(b[2])

			return

		if self.box:
			self.drag_motion(e)
			self.canvas.delete(self.box['item'])
			self.box = None
			if len(self.selection) == 1:
				self.audition()

			return

		if not self.drag:
			return
		self.drag_motion(e)
		d = self.drag
		self.drag = None
		self.canvas.delete('snap_preview')
		delta = d['target']

		if not delta:
			if d['mode'] == 'body' or (d['mode'] in ('length', 'start') and abs(self.canvas.canvasx(e.x) - d['x']) < 3):
				self.set_selection(self.selection)
				self.seek(self.tick_at(e))
				self.audition()

			return

		if d['mode'] == 'length':
			self.commit({i: {'duration': v} for i, v in d['durations'].items() if v != self.notes[i].duration})
		elif d['mode'] == 'start':
			n = self.notes[d['index']]
			add = [(n.tick + delta, n.pitch, n.duration - delta, self.seq.event(n.offset).raw[0] & 63)]
			if not self.apply_splice({d['index']}, add):
				self.refresh(selection=self.selection)
		elif d['mode'] == 'time':
			add = [(
				n.tick + delta,
				n.pitch,
				n.duration,
				self.seq.event(n.offset).raw[0] & 63,
			) for i in sorted(self.selection) for n in [self.notes[i]]]

			if not self.apply_splice(self.selection, add):
				self.refresh(selection=self.selection)
		else:
			self.commit({i: {'pitch': self.seq.event(self.notes[i].offset).value + delta} for i in self.selection})
			self.audition()

	def cancel_drag(self, e=None):
		if self.box and self.is_playing():
			self.canvas.delete(self.box['item'])
			self.box = None
		elif self.drag or self.box:
			self.refresh(selection=self.selection)

		self.scrub = None
		self.background = None
		self.pan_end()

	def double_note(self, e):
		if self.seq and not getattr(e, 'state', 0) & 1:
			tempo = self.tempo_label_at(e)
			if tempo:
				self.skip_release = True
				self.safe(lambda: self.edit_controller(tempo[0], tempo[1], tempo[3]))
				return 'break'

			marker = self.instrument_label_at(e)
			if marker is not None:
				self.skip_release = True
				self.safe(lambda: self.edit_instrument_marker(marker))
				return 'break'

		if not self.seq or self.mode.get() != 'Selection Mode' or getattr(e, 'state', 0) & 1:
			return self.pick(e)
		if self.marker_seek(e):
			return 'break'

		item = self.hit(e, all_tracks=True)
		if item is None:
			return self.pick(e)

		self.cancel_audition()
		self.drag = None
		self.background = None
		self.scrub = None
		self.pan_end()

		if self.box:
			self.canvas.delete(self.box['item'])
			self.box = None
		if item in self.item_indices:
			self.set_selection({self.item_indices[item]})
		else:
			self.set_selection(set())

		self.skip_release = True
		self.seek(self.roll_items[item].tick)
		return 'break' 

	def edit_duration(self, item=None):
		if self.is_playing() or not self.seq or self.table is None:
			return
		o = self.row_offsets.get(item)
		if o is None:
			return

		event = self.seq.event(o)
		if event.kind not in ('Note', 'Instrument'):
			return
			
		# jump to the viewed track only when editing an event
		if self.event_track.get() != self.track.get():
			self.track.set(self.event_track.get())
			self.change_track()
		if event.kind == 'Instrument':
			tick = next((tick for tick, e in self.events if e.offset == o), 0)
			self.seek(tick)
			self.instrument.focus_set()
			return

		if event.kind != 'Note':
			return
		matches = [i for i, n in enumerate(self.notes) if n.offset == o]
		if not matches:
			return

		index = self.sel_idx if self.sel_idx in matches else matches[0]
		d = simpledialog.askinteger(
			'Duration',
			'Ticks (48 per quarter note)',
			initialvalue=event.duration,
			minvalue=0,
			maxvalue=65535,
		)

		if d is not None:
			self.set_selection({index})
			self.commit({index: {'duration': d}})


	# ----------------------------------------------------
	# Song Structure
	# ----------------------------------------------------
	def struct_menu_update(self):
		enabled = bool(self.seq and not self.is_playing())
		for i in range(2, self.struct_menu.index('end') + 1):
			if self.struct_menu.type(i) == 'command':
				self.struct_menu.entryconfigure(i, state='normal' if enabled else 'disabled')
		if self.seq:
			l = song_layout(self.seq)
			loop = f'loop {l.loop:,}-{l.end:,}' if l.loop is not None else 'no native loop'
			self.struct_menu.entryconfigure(
				0,
				label=f'{l.end:,} ticks | {loop} | {song_tempo(self.seq):.2f} BPM',
			)
		else:
			self.struct_menu.entryconfigure(0, label='Load a song first')

	def struct_dialog(self, op):
		if not self.seq or self.is_playing():
			return
		l = song_layout(self.seq)
		p = round(self.playhead)
		snap = NOTE_STEPS[self.duration_snap.get()]
		info = f'Arrangement: 0-{l.end:,} ticks\n'

		def ask(label, prompt, default, lo, hi):
			return simpledialog.askinteger(
				label,
				info + '\n' + prompt,
				initialvalue=min(hi, max(lo, default)),
				minvalue=lo,
				maxvalue=hi,
				parent=self.root,
			)

		a = p
		b = None

		if op == 'tempo':
			a = simpledialog.askfloat(
				'Edit tempo',
				f'Current initial tempo: {song_tempo(self.seq):.2f} BPM.\nEnter new BPM. Existing tempo changes are scaled proportionally.',
				initialvalue=round(song_tempo(self.seq), 2),
				minvalue=1,
				maxvalue=1000,
				parent=self.root,
			)
		elif op == 'insert':
			if p > l.end:
				raise ValueError('Oops. Place the playhead within the arrangement, not a later preview repetition.')
			b = ask(
				'Insert time at playhead',
				f'Insert how many ticks of silence at tick {p:,}?',
				max(snap, 192),
				1,
				MAX_TICKS - l.end,
			)
			if b is None:
				return
		elif op in ('remove', 'duplicate'):
			a = ask(
				'Remove time range' if op == 'remove' else 'Duplicate time range',
				'Start tick (inclusive):',
				p,
				0,
				l.end - 1,
			)
			if a is None:
				return

			b = ask('End of time range', 'End tick (exclusive):', a + 192, a + 1, l.end)
			if b is None:
				return
		elif op == 'length':
			a = ask(
				'Set song length',
				'New arrangement length in ticks. Extending adds silence. Shortening removes notes and controls past the new end.',
				l.end,
				1,
				MAX_TICKS,
			)

		if a is None:
			return
		if op == 'tempo':
			self.apply_struct(op, a)
			return
		if op == 'loop_start' and a >= l.end:
			raise ValueError('Oops. Loop start must precede the arrangement end. Set loop end or song length first.')
		if not messagebox.askyesno('Rebuild native arrangement',
			'This rewrites the arrangement across all tracks and synchronizes existing infinite loops to one global loop. Short patterns are expanded and recompressed. Notes crossing cut or loop boundaries may be shortened.\n\nDue to these changes the size may grow past the limit and require ROM relocation.\n\nContinue? This action can be undone.', parent=self.root):
			return

		self.apply_struct(op, a, b)

	def apply_struct(self, op, a, b=None):
		if not self.seq or self.is_playing():
			return False
		old = self.seq.bytes()
		candidate = change_tempo(self.seq, a) if op == 'tempo' else restructure(self.seq, op, int(a), b)[0]
		self.seq = candidate
		self.record_edit(old)

		if op != 'tempo':
			self.track_ends = preview_ends(candidate)
		self.vol_refs.clear()
		self.refresh()
		self.canvas.focus_set()
		l = song_layout(candidate)
		self.status.set(f'Song structure: {l.end:,} ticks | {song_tempo(candidate):.2f} BPM | {len(candidate.data):,} native bytes')

		return True

	def clear_song(self):
		if not self.seq:
			return
		if self.is_playing():
			messagebox.showinfo('Clear All Tracks', 'Stop playback before clearing the theme.', parent=self.root)
			return
		if not messagebox.askyesno('Clear All Tracks',
			'Clear all notes, loops, instrument changes, and effects from ALL tracks in this theme?\n\nThe track slots, arrangement length and initial tempo will be retained. Each track will be set to a piano and a default volume.\n\nThis action can be undone.', default='no', icon='warning', parent=self.root):
			return

		old = self.seq.bytes()
		end = max(192, song_layout(self.seq).end)
		tempo_value = max(1, min(65535, round(song_tempo(self.seq) / BPM_FACTOR)))
		data = bytearray(33)
		data[0] = old[0]
		first = next(iter(self.seq.pointers))

		for t in self.seq.pointers:
			struct.pack_into('>H', data, 1 + 2 * (t - 1), len(data))
			if t == first:
				data.extend(bytes([0xc1]) + struct.pack('>H', tempo_value))
			data.extend(bytes([0xc2, 0, 0xc4, 22, 0xc6, 80]))
			data.extend(encode_rest(end))
			data.append(0xff)

		candidate = check_sequence(data)
		self.seq = candidate
		self.record_edit(old)
		self.track_ends = preview_ends(candidate)
		self.vol_refs.clear()
		self.set_metro(False)
		self.playhead = 0.

		self.refresh(reset_view=True)
		self.status.set('All Tracks Cleared')


	# ----------------------------------------------------
	# History and Sequence Files
	# ----------------------------------------------------
	def record_edit(self, old):
		if self.seq.bytes() != old:
			self.hist_limits[old] = dict(self.track_ends)
			self.history.append(old)
			self.redo_stack.clear()

	def undo(self, e=None):
		if self.is_playing():
			return 'break'
		if self.history:
			current = self.seq.bytes()
			self.hist_limits[current] = dict(self.track_ends)
			self.redo_stack.append(current)
			self.restore_history(self.history.pop(), current)

		return 'break'

	def redo(self, e=None):
		if self.is_playing():
			return 'break'
		if self.redo_stack:
			current = self.seq.bytes()
			self.hist_limits[current] = dict(self.track_ends)
			self.history.append(current)
			self.restore_history(self.redo_stack.pop(), current)

		return 'break'

	def restore_history(self, data, current):
		previous = list(self.seq.pointers)
		self.seq = Sequence(data)
		tracks = list(self.seq.pointers)
		self.track_ends = dict(self.hist_limits.get(data) or preview_ends(self.seq))
		self.vol_refs.clear()
		
		# rebuild the mixer if the tracks changed
		structural = previous != tracks or (current in self.track_history_states and data in self.track_history_states)
		mixer_open = structural and self.mixer_window is not None

		if structural:
			self.close_mixer()
			active, muted = self.track_history_states.get(data, (tracks[0], set()))
			self.muted = set(muted) & set(tracks)
			self.track['values'] = tracks
			self.track.set(str(active if active in tracks else tracks[0]))

		self.refresh()
		if mixer_open:
			self.mixer()

	def save(self):
		if not self.seq:
			return
		p = self.choose_file(
			'save_sequence',
			save=True,
			title='Save raw CPS-3 sequence',
			filetypes=SEQ_TYPES,
			defaultextension='.seq',
			initialfile=f'theme{self.rom_song:02d}_modified.seq' if self.rom_song is not None else Path(self.path).stem + '_modified.seq',
		)

		if p:
			Path(p).write_bytes(self.seq.bytes())
			self.remember_dir('save_sequence', p)
			self.saved_bytes = self.seq.bytes()
			self.update_title()
			self.status.set('Saved native sequence: ' + p)

	def clear_temp_sf(self):
		if self.temp_sf_dir is not None:
			self.temp_sf_dir.cleanup()
			self.temp_sf_dir = None


	# ----------------------------------------------------
	# SoundFont Preview
	# ----------------------------------------------------
	def sf(self, p=None):
		if p is None:
			return self.load_soundfont()
		if not p:
			self.status.set('Sequence loaded without a SoundFont; use File > Load Soundfont to enable audio.')
			return
			
		# check the sf2 before touching the synth
		data = read_hftf_soundfont(p)
		import fluidsynth
		changes = []
		if os.environ.get('HFTF_ORIGINAL_TUNING') != '1':
			data, changes = fix_sf2(data)

		self.stop()
		directory = None
		new_synth = None

		try:
			# tune a temp copy of the sf2
			directory = tempfile.TemporaryDirectory(prefix='hftf_sf2_')
			path = str(Path(directory.name) / 'preview.sf2')
			Path(path).write_bytes(data)
			new_synth = fluidsynth.Synth(gain=.5, channels=32, **{"synth.reverb.active": 0})
			new_id = new_synth.sfload(path)
			if new_id < 0:
				raise ValueError('Oops. SoundFont load failed')

			new_synth.start()
		except Exception:
			if new_synth:
				new_synth.delete()
			if directory:
				directory.cleanup()
			raise

		if self.synth:
			self.synth.delete()
		self.clear_temp_sf()
		self.temp_sf_dir = directory
		self.synth = new_synth
		self.sfid = new_id
		self.sf_path = str(p)

		self.tuning_changes = changes
		self.status.set('SoundFont loaded!' if changes else 'SoundFont loaded!')

	def close_mixer(self):
		if self.mixer_window is not None:
			self.mixer_window.destroy()
			self.mixer_window = None
			self.vol_ctrls = {}


	# ----------------------------------------------------
	# Mixer and Metronome
	# ----------------------------------------------------
	def mixer(self):
		if not self.seq:
			raise ValueError('Oops. Open a sequence first.')
		if self.mixer_window is not None:
			self.mixer_window.deiconify()
			self.mixer_window.lift()
			return

		w = self.mixer_window = tk.Toplevel(self.root)
		w.title('Mixer - Track Playback')
		w.iconphoto(False, self.app_icon)

		if os.name == 'nt':
			try:
				w.iconbitmap(str(SAVE_DIR / 'icon.ico'))
			except tk.TclError:
				pass

			w.bind('<Map>', lambda e: self.set_icon(e, w), add='+')
			w.after_idle(lambda: self.set_icon(window=w))

		w.protocol('WM_DELETE_WINDOW', self.close_mixer)
		self.mixer_vars = {}

		for t in self.seq.pointers:
			v = tk.BooleanVar(value=t not in self.muted)
			self.mixer_vars[t] = v
			row = ttk.Frame(w)
			row.pack(fill='x', padx=18, pady=2)
			ttk.Checkbutton(
				row,
				text=f'Track {t}',
				variable=v,
				command=lambda t=t, v=v: self.set_enabled(t, v.get()),
			).pack(side='left')
			profile = self.seq.vol_profile(t)

			peak = max(profile.values(), default=0)
			amount = tk.DoubleVar(value=peak)
			label = ttk.Label(row, text=str(peak) if profile else 'N/A', width=6)
			label.pack(side='right')
			slider = ttk.Scale(
				row,
				from_=0,
				to=127,
				variable=amount,
				command=lambda value, l=label: l.configure(text=str(round(float(value)))),
			)
			slider.pack(side='right', fill='x', expand=True, padx=8)

			self.vol_ctrls[t] = (amount, label, slider)
			slider.bind('<ButtonRelease-1>', lambda e, t=t, a=amount: self.vol_release(t, a))
			slider.bind('<Return>', lambda e, t=t, a=amount: self.vol_release(t, a))

		row = ttk.Frame(w)
		row.pack(fill='x', padx=18, pady=(8, 2))
		self.metro_var = tk.BooleanVar(value=self.metro_on)
		ttk.Checkbutton(
			row,
			text='Metronome',
			variable=self.metro_var,
			command=lambda: self.set_metro(self.metro_var.get()),
		).pack(side='left')
		self.metro_amount = tk.DoubleVar(value=self.metro_vol)
		self.metro_label = ttk.Label(row, text=str(self.metro_vol), width=6)
		self.metro_label.pack(side='right')

		ttk.Scale(row, from_=0, to=127, variable=self.metro_amount, command=self.set_metro_vol).pack(
			side='right',
			fill='x',
			expand=True,
			padx=8,
		)
		self.sync_mixer()
		bar = ttk.Frame(w)
		bar.pack(padx=10, pady=10)

		for label, enabled in [('Enable All', True), ('Mute All', False)]:
			ttk.Button(bar, text=label, command=lambda enabled=enabled: self.enable_all(enabled)).pack(
				side='left',
				padx=3,
			)

		ttk.Button(bar, text="Solo Current Track", command=self.solo_track).pack(side='left', padx=3)

	def set_metro(self, enabled):
		self.metro_on = bool(enabled)
		if self.mixer_window is not None and hasattr(self, 'metro_var'):
			self.metro_var.set(self.metro_on)
		if not enabled and self.synth:
			self.synth.noteoff(METRO_CH, METRO_PITCH)

	def set_metro_vol(self, value):
		self.metro_vol = round(float(value))
		self.metro_label.configure(text=str(self.metro_vol))
		if self.synth:
			self.synth.cc(METRO_CH, 7, self.metro_vol)

	def solo_track(self):
		if not self.seq:
			return
		self.set_metro(False)
		current = int(self.track.get())

		for t in self.seq.pointers:
			enabled = t == current
			self.set_enabled(t, enabled)
			if self.mixer_window is not None:
				self.mixer_vars[t].set(enabled)

	def enable_all(self, enabled):
		self.set_metro(enabled)
		for t in self.seq.pointers:
			self.set_enabled(t, enabled)
			if self.mixer_window is not None:
				self.mixer_vars[t].set(enabled)

	def set_enabled(self, t, enabled):
		if enabled:
			self.muted.discard(t)
		else:
			self.muted.add(t)
			if self.synth:
				for p in range(128):
					self.synth.noteoff(t - 1, p)
				for key in list(self.live_notes):
					if key[0] == t - 1:
						self.live_notes.pop(key)


	# ----------------------------------------------------
	# Velocity, Pitch and Vibrato Lanes
	# ----------------------------------------------------
	def lane_snap_change(self, e=None):
		self.lane_steps[self.lane] = self.lane_snap.get()
		self.canvas.focus_set()

	def choose_lane(self, name):
		if name != self.lane_var.get():
			self.lane_var.set(name)
			self.switch_lane()
		else:
			self.canvas.focus_set()

	def draw_lane_tabs(self):
		# lift the active tab a bit
		for name, tab in self.lane_tabs.items():
			active = name == self.lane_var.get()
			tab.configure(bg='#ffffff' if active else '#d4d4d4',
							fg='#18212c' if active else '#444444',
							relief='raised' if active else 'flat')
			tab.pack_configure(ipady=3 if active else 0)

	def switch_lane(self):
		self.lane = self.lane_var.get()
		self.draw_lane_tabs()
		self.vel_drag = None
		self.bend_drag = None
		self.lane_drag_base = None
		self.lane_snap.configure(values=[f'{i/4:g}' for i in range(1, 9)] if self.lane == 'Pitch' else [str(i) for i in range(1, 9)])
		self.lane_snap.set(self.lane_steps[self.lane])

		self.bend_pick = None
		self.bend_sel.clear()
		self.bend_group.clear()
		self.lane_box = None

		if self.lane == 'Vibrato':
			self.vib_panel.pack(side='left')
		else:
			self.vib_panel.pack_forget()

		if self.lane == 'Volume':
			self.volume_panel.pack(side='left')
		else:
			self.volume_panel.pack_forget()

		self.draw_vel()
		self.canvas.focus_set()

	def switch_vibrato(self, e=None):
		self.bend_drag = None
		self.bend_pick = None
		self.bend_sel.clear()
		self.bend_group.clear()
		self.lane_box = None
		self.lane_drag_base = None
		self.draw_vel()

		self.canvas.focus_set()

	def ctrl_op(self):
		if self.lane == 'Vibrato':
			return 0xc5 if self.vib_param.get() == 'Depth' else 0xe1
		if self.lane == 'Volume':
			return 0xc6 if self.volume_param.get() == 'Master' else 0xc8

		return {'Pan': 0xc7, 'Tremolo': 0xe2, 'Portamento': 0xc9}.get(self.lane, 0xc3)

	def continuous_lane(self):
		return self.lane in ('Pan', 'Volume', 'Tremolo', 'Portamento')

	def lane_default(self):
		return CTRL_DEFAULTS.get(self.ctrl_op(), 0)

	def lane_max(self):
		return CTRL_LIMITS[self.ctrl_op()][1]

	def vib_at(self, opcode, tick):
		ticks, values = self.vib_ctrls.get(opcode, ([], []))
		i = bisect_right(ticks, tick)
		return values[i - 1] if i else 0

	def refresh_vib(self):
		if self.lane != 'Vibrato' or not self.seq:
			return
		tick = self.bend_pick[0] if self.bend_pick else self.playhead
		depth = self.vib_at(0xc5, tick)
		rate = self.vib_at(0xe1, tick)

		if self.bend_drag:
			if self.ctrl_op() == 0xc5:
				depth = self.bend_drag[2]
			else:
				rate = self.bend_drag[2]

		cents = VIB_DEPTH_TABLE[min(depth, 127)] * 100 / 256
		hz = LFO_RATE_TABLE[min(rate, 127)] * 59.599491 / (65536 * 4)
		prefix = 'Point' if self.bend_pick else 'Cursor'
		text = f'{prefix}: {int(tick):,}  |  Depth {depth} (~{cents:.1f} cents)  |  Rate {rate} (~{hz:.2f} Hz)'

		if not depth or not rate:
			text += '  |  Inactive'
		if self.vib_info.get() != text:
			self.vib_info.set(text)

	def lane_pan_start(self, e):
		if not self.seq:
			return 'break'
		self.lane_pan = (e.x, e.y, e.num, False)
		self.pan_start(e)
		return 'break'

	def lane_pan_motion(self, e):
		if self.lane_pan:
			x, y, num, moved = self.lane_pan
			if moved or max(abs(e.x - x), abs(e.y - y)) >= 4:
				self.lane_pan = (x, y, num, True)
				self.pan_motion(e)
				self.draw_vel()

		return 'break'

	def lane_pan_end(self, e):
		state = self.lane_pan
		self.lane_pan = None
		self.pan_end()
		if state and state[2] == 3 and not state[3] and max(abs(e.x - state[0]), abs(e.y - state[1])) < 4:
			self.bend_delete(e)

		return 'break'

	def lane_wheel(self, e):
		if self.lane != 'Pitch':
			return 'break'
		direction = 1 if getattr(e, 'num', 0) == 4 or getattr(e, 'delta', 0) > 0 else -1
		self.bend_center = max(-10, min(10, self.bend_center + direction * 2))
		self.draw_vel()
		return 'break'

	def bend_y(self, v):
		if self.lane != 'Pitch':
			return 77 - v * 64 / self.lane_max()
		return 45 - (v * 12 / 128 - self.bend_center) * 16

	def bend_points(self):
		opcode = self.ctrl_op()
		return [(
			t,
			e.offset,
			e.value if opcode != 0xc3 or e.value < 128 else e.value - 256,
		) for t, e in self.events if e.raw[0] == opcode]

	def bend_boundaries(self):
		# channel automation carries on through rests
		if self.continuous_lane():
			return set(), set()

		# end points go on the last sounding tick
		limit = self.lane_end()
		starts = {n.tick for n in self.notes if n.tick < limit}
		ends = {n.tick + max(1, n.duration) - 1 for n in self.notes
				if n.tick + max(1, n.duration) - 1 < limit}
		return starts, ends

	def bend_guides(self, pts=None):
		pts = sorted(self.bend_points() if pts is None else pts, key=lambda p: p[0])
		ticks = [p[0] for p in pts]
		starts, ends = self.bend_boundaries()
		return [(t, None, pts[i - 1][2] if i else 0)
				for t in sorted((starts | ends) - set(ticks))
				for i in [bisect_right(ticks, t)]]

	def bend_handle_positions(self):
		# spread out handles without moving the ticks
		starts, ends = self.bend_boundaries()
		shift = max(0., (12. - self.scale) / 2.)
		offsets = {}
		for t in ends - starts:
			if t + 1 in starts:
				offsets[t] = -shift
				offsets[t + 1] = shift

		return offsets

	def bend_handle_x(self, tick, offsets, x0):
		return 65 + tick * self.scale - x0 + offsets.get(tick, 0.)

	def bend_edit_plan(self, edits):
		# add an end point if the note has room for one
		edits = dict(edits)
		if self.continuous_lane():
			return edits

		actual = {t for t, _, _ in self.bend_points()}
		starts, ends = self.bend_boundaries()
		ticks = sorted(actual | starts | ends | set(edits))

		for tick, (offset, value) in list(edits.items()):
			if offset is not None or tick in actual:
				continue
			i = bisect_right(ticks, tick)
			if i == len(ticks):
				continue

			end = ticks[i]
			if end not in ends or end in starts or end in actual or end in edits:
				continue

			if any(n.tick <= tick < end == n.tick + max(1, n.duration) - 1 for n in self.notes):
				edits[end] = (None, value)

		return edits

	def bend_drag_edits(self):
		if self.bend_drag is None:
			return {}
		t = self.bend_drag[0]
		original = self.lane_drag_base[1]
		return self.bend_edit_plan({k: (offset, v) for k, (offset, v) in self.bend_group.items()
									if v != original[k] or (k == t and offset is None and len(original) == 1)})

	def draw_bends(self):
		c = self.vel_canvas
		c.delete('all')
		w = c.winfo_width()
		x0 = self.canvas.canvasx(0)
		y = self.bend_y
		vibrato = self.lane == 'Vibrato'
		continuous = self.continuous_lane()

		color = '#89d9f4' if vibrato else '#e7a9ff'
		guide_fill = '#35525c' if vibrato else '#59485e'
		guide_outline = '#5997aa' if vibrato else '#a67ba9'
		point_outline = '#245366' if vibrato else '#50245f'

		if continuous:
			color = {'Pan': '#73d5ff', 'Volume': '#8ce29d', 'Tremolo': '#e7a9ff', 'Portamento': '#ffca75'}[self.lane]
			point_outline = '#252c32'
		if vibrato or continuous:
			maximum = self.lane_max()
			for raw in (0, (maximum+1)//4, (maximum+1)//2, 3*(maximum+1)//4, maximum):
				yy = y(raw)
				c.create_line(65, yy, w, yy, fill='#858585' if raw == 0 else '#505050')
				c.create_text(59, yy, text=str(raw), anchor='e', fill='#ddd', font=('TkDefaultFont', 8))

			for tick, event in self.events:
				if vibrato and event.raw[0] == 0xe0:
					x = 65 + tick * self.scale - x0
					if 65 <= x <= w:
						c.create_line(x, 0, x, c.winfo_height(), fill='#e5ad60', dash=(2, 3))
						c.create_text(
							x + 3,
							3,
							text=f'LFO Reset {event.value}',
							anchor='nw',
							fill='#e5ad60',
							font=('TkDefaultFont', 7),
						)
		else:
			for sem in range(-12, 13, 2):
				yy = y(sem * 128 / 12)
				if 10 <= yy <= 83:
					c.create_line(65, yy, w, yy, fill='#858585' if sem == 0 else '#505050')
					c.create_text(
						59,
						yy,
						text=f'{sem:+d}' if sem else '0',
						anchor='e',
						fill='#ddd',
						font=('TkDefaultFont', 8),
					)

		pts = self.bend_points()
		if self.bend_drag:
			src_ticks = {t for t, _, _ in pts}
			values = {}

			for tick, (_, v) in self.bend_drag_edits().items():
				starts = [tick]
				if self.loop_markers and tick >= self.loop_markers[0]:
					a, b = self.loop_markers
					period = b - a
					phase = a + (tick - a) % period
					starts = range(phase, self.song_end, period)

				values.update((t, v) for t in starts)

			segments = [] if continuous else ctrl_segments(self.notes, pts, values, self.song_end)
			pts = [(t, o, values.get(t, v)) for t, o, v in pts]
			pts.extend((t, None, v) for t, v in values.items() if t not in src_ticks)
			restores = {b: restore for a, b, restore in segments if b < self.song_end and b not in src_ticks and b not in values and restore != values[a]}
			pts.extend((t, None, v) for t, v in restores.items())

		pts.sort(key=lambda p: p[0])
		ticks = [p[0] for p in pts]

		def xx(t):
			return 65 + t * self.scale - x0

		# merge overlaps so the curve is only drawn once
		spans = []
		for n in sorted(self.notes, key=lambda n: n.tick):
			a, b = n.tick, n.tick + max(1, n.duration)
			if spans and a <= spans[-1][1]:
				spans[-1] = (spans[-1][0], max(b, spans[-1][1]))
			else:
				spans.append((a, b))

		if continuous:
			spans = [(0, self.lane_end())]

		def horizontal(a, b, v):
			l, r = max(65, xx(a)), min(w, xx(b))
			if r > l:
				c.create_line(l, y(v), r, y(v), fill=color, width=2, tags='bend_curve')

		for a, b in spans:
			if xx(b) < 65 or xx(a) > w:
				continue
			i = bisect_right(ticks, a)
			v = pts[i - 1][2] if i else self.lane_default()
			last = a

			for t, o, nv in pts[i:bisect_left(ticks, b)]:
				horizontal(last, t, v)
				x = xx(t)
				if 65 <= x <= w:
					c.create_line(x, y(v), x, y(nv), fill=color, width=2, tags='bend_curve')
				last, v = t, nv

			horizontal(last, b, v)

		offsets = self.bend_handle_positions()
		starts, ends = self.bend_boundaries()

		# squares for ends and circles for the rest
		for guide, handles in ((True, self.bend_guides(pts)), (False, pts)):
			for t, _, v in handles:
				if t >= self.lane_end():
					continue
				x, yy = self.bend_handle_x(t, offsets, x0), y(v)

				if 65 <= x <= w and 0 <= yy <= c.winfo_height():
					radius = 3 if guide else 4
					if offsets.get(t):
						c.create_line(xx(t), yy, x, yy, fill=guide_outline if guide else color)
					shape = c.create_rectangle if t in ends - starts else c.create_oval
					shape(x - radius, yy - radius, x + radius, yy + radius,
							fill='#fff5b0' if t in self.bend_sel else guide_fill if guide else color,
							outline=guide_outline if guide else point_outline,
							tags='bend_guide' if guide else 'bend_point')

		c.create_rectangle(0, 0, 64, 10, fill=self.lane_color(), outline='')
		c.create_text(
			4,
			5,
			text=self.vib_param.get() if vibrato else self.volume_param.get() if self.lane == 'Volume' else 'Raw only' if self.lane == 'Portamento' else self.lane if continuous else 'Semitones',
			anchor='w',
			fill='white',
			font=('TkDefaultFont', 7),
		)

		self.refresh_vib()
		self.draw_lane_box()

	def bend_handle_hit(self, e):
		if e.x < 65:
			return None
		x0 = self.canvas.canvasx(0)
		offsets = self.bend_handle_positions()
		hits = []

		for p in self.lane_points().values():
			x = self.bend_handle_x(p[0], offsets, x0)
			dx, dy = x - e.x, self.bend_y(p[2]) - e.y
			if 65 <= x and abs(dx) <= 5 and abs(dy) <= 5:
				hits.append((dx * dx + dy * dy, p))

		return min(hits, key=lambda hit: hit[0])[1] if hits else None

	def bend_hit(self, e):
		p = self.bend_handle_hit(e)
		return p if p is not None and p[1] is not None else None

	def bend_start(self, e):
		if not self.seq or self.is_playing() or e.x < 65:
			return
		raw_tick = max(0, round((e.x + self.canvas.canvasx(0) - 65) / self.scale))
		pts = sorted(self.bend_points(), key=lambda p: p[0])

		p = self.bend_handle_hit(e)
		if p is None:
			i = bisect_right([a for a, _, _ in pts], raw_tick)
			inherited = pts[i - 1][2] if i else self.lane_default()
			on_line = (self.continuous_lane() or any(n.tick <= raw_tick < n.tick + max(1, n.duration) for n in self.notes)) and abs(self.bend_y(inherited) - e.y) <= 4

			if on_line:
				tick = raw_tick
				value = inherited
			else:
				step = NOTE_STEPS[self.duration_snap.get()]
				tick = max(0, self.beat_origin + round((raw_tick - self.beat_origin) / step) * step)

				# keep the snap inside the note
				note = next((n for n in reversed(self.notes) if n.tick <= raw_tick < n.tick + max(1, n.duration)), None)
				if note is not None and not self.continuous_lane():
					tick = max(note.tick, min(tick, note.tick + max(1, note.duration) - 1))
				snap = float(self.lane_snap.get())

				if self.lane != 'Pitch':
					maximum = self.lane_max()
					value = max(0, min(maximum, round(round((77 - e.y) * maximum / 64 / snap) * snap)))
				else:
					sem = round((self.bend_center + (45 - e.y) / 16) / snap) * snap
					value = max(-128, min(127, round(sem * 128 / 12)))

			if tick >= self.lane_end():
				return
			p = next((q for q in reversed(pts) if q[0] == tick), None) or (tick, None, value)

		if p[0] >= self.lane_end():
			return
		if p[0] not in self.bend_sel:
			self.bend_sel = {p[0]}
		self.bend_pick = p[:2]
		self.bend_drag = p
		points = self.lane_points()
		points[p[0]] = p

		self.lane_drag_base = (e.y, {t: points[t][2] for t in self.bend_sel if t in points})
		self.bend_group = {t: (points[t][1], points[t][2]) for t in self.lane_drag_base[1]}
		self.draw_vel()

	def bend_motion(self, e):
		if self.bend_drag is None or self.is_playing():
			return
		t, o, _ = self.bend_drag
		origin, values = self.lane_drag_base
		snap = float(self.lane_snap.get())

		if self.lane != 'Pitch':
			delta = round((origin - e.y) * self.lane_max() / 64 / snap) * snap
			lo = 0
		else:
			delta = round((origin - e.y) / 16 / snap) * snap * 128 / 12
			lo = -128

		self.bend_group = {k: (offset, max(lo, min(self.lane_max(), round(values[k] + delta)))) for k, (offset, _) in self.bend_group.items()}
		self.bend_drag = (t, o, self.bend_group[t][1])
		self.draw_vel()

	def bend_release(self, e):
		if self.bend_drag is None:
			return
		self.bend_motion(e)
		t, o, _ = self.bend_drag
		edits = self.bend_drag_edits()
		self.bend_drag = None
		self.bend_group = {}

		self.lane_drag_base = None
		if not self.is_playing() and edits:
			self.safe(lambda: self.apply_bends(edits, t))
		self.draw_vel()
		self.canvas.focus_set()

	def bend_delete(self, e):
		if self.lane == 'Velocity' or not self.seq or self.is_playing():
			return
		p = self.bend_hit(e)
		if p:
			ticks = set(self.bend_sel) if p[0] in self.bend_sel else {p[0]}
			self.safe(lambda: self.delete_bend_group(ticks))

	def delete_bend_group(self, ticks):
		# delete real points only and keep one undo for the group
		if self.is_playing() or not self.seq:
			return
		old = self.seq.bytes()
		track = int(self.track.get())
		opcode = self.ctrl_op()
		offsets = {o for t, o, _ in self.bend_points() if t in ticks}
		if not offsets:
			return
		candidate = Sequence(old)
		for offset in sorted(offsets, reverse=True):
			candidate.edit_ctrl(track, 0, offset, None, opcode)
		validate(candidate.bytes()).require()
		self.seq = candidate
		self.record_edit(old)
		cursor = self.playhead
		self.refresh(selection=set(self.selection), keep_play=True)
		self.seek(cursor)

	def apply_bend(self, tick, offset, value):
		old = self.seq.bytes()
		track = int(self.track.get())
		cursor = self.playhead
		candidate = Sequence(old)

		if self.continuous_lane():
			candidate.edit_ctrl(track, tick, offset, value, self.ctrl_op(), scoped=True)
		else:
			candidate.edit_ctrl_span(track, tick, offset, value, self.ctrl_op())

		validate(candidate.bytes()).require()
		self.seq = candidate
		self.record_edit(old)
		self.refresh(keep_play=True)
		self.seek(cursor)

	def apply_bends(self, edits, anchor):
		old = self.seq.bytes()
		track = int(self.track.get())
		opcode = self.ctrl_op()
		cursor = self.playhead
		selected = set(self.selection)
		points = set(self.bend_sel)
		edits = self.bend_edit_plan(edits)

		candidate = Sequence(old)
		bounds = loop_bounds(candidate.timeline(track)[1])

		# same loop phase = same native segment
		phases = {}
		for tick, (_, value) in edits.items():
			phase = tick
			if bounds and tick >= bounds[0]:
				phase = bounds[0] + (tick - bounds[0]) % (bounds[1] - bounds[0])
			if phase in phases and phases[phase] != value:
				raise ValueError('Oops. Selected loop occurrences require conflicting controller values')

			phases[phase] = value

		# edit right to left so restores stop at the next edited point
		for tick, value in sorted(phases.items(), reverse=True):
			trace = candidate.timeline(track, loop_passes=1)[1]
			offset = next((event.offset for t, event in reversed(trace) if t == tick and event.raw[0] == opcode), None)
			if self.continuous_lane():
				candidate.edit_ctrl(track, tick, offset, value, opcode, scoped=True)
			else:
				candidate.edit_ctrl_span(track, tick, offset, value, opcode)

		if candidate.bytes() == old:
			return
		validate(candidate.bytes()).require()
		self.seq = candidate
		self.record_edit(old)
		self.refresh(selection=selected, keep_play=True)
		self.seek(cursor)

		available = self.lane_points()
		self.bend_sel = points & set(available)
		self.bend_pick = available[anchor][:2] if anchor in available else None

	def lane_end(self):
		return min(self.song_end, self.events[-1][0]) if self.events else 0

	def lane_points(self):
		# use ticks cuz offsets can move
		return {t: (t, o, v) for t, o, v in self.bend_guides() + self.bend_points() if t < self.lane_end()}

	def vel_value(self, index):
		return self.seq.event(self.notes[index].offset).raw[0] & 63

	def lane_handles(self):
		x0 = self.canvas.canvasx(0)
		if self.lane == 'Velocity':
			return [(
				i,
				65 + n.tick * self.scale - x0,
				77 - self.vel_value(i) * 60 / 63,
			) for i, n in enumerate(self.notes)]

		offsets = self.bend_handle_positions()
		return [(t, self.bend_handle_x(t, offsets, x0), self.bend_y(v)) for t, _, v in self.lane_points().values()]

	def lane_box_start(self, e):
		if not self.seq or self.is_playing() or e.x < 65:
			return 'break'
		self.vel_drag = None
		self.bend_drag = None
		self.bend_group.clear()
		self.lane_drag_base = None
		base = set(self.selection if self.lane == 'Velocity' else self.bend_sel)

		hits = [(key, x, y) for key, x, y in self.lane_handles() if x >= 65 and abs(x - e.x) <= 7 and abs(y - e.y) <= 8]
		if hits:
			base.add(min(hits, key=lambda p: (p[1] - e.x) ** 2 + (p[2] - e.y) ** 2)[0])
		self.lane_box = (e.x, e.y, e.x, e.y, base)
		self.lane_box_drag(e)
		return 'break'

	def lane_box_drag(self, e):
		x, y, _, _, base = self.lane_box
		self.lane_box = (x, y, e.x, e.y, base)
		l, r = sorted((x, e.x))
		t, b = sorted((y, e.y))
		group = base | {key for key, px, py in self.lane_handles() if max(65, l) <= px <= r and t <= py <= b}

		if self.lane == 'Velocity':
			self.set_selection(group)
		else:
			self.bend_sel = group
			points = self.lane_points()
			self.bend_pick = points[min(group)][:2] if group else None
			self.draw_vel()

	def draw_lane_box(self):
		if self.lane_box:
			x, y, xx, yy, _ = self.lane_box
			self.vel_canvas.create_rectangle(
				max(65, x),
				y,
				max(65, xx),
				yy,
				outline='#fff5b0',
				width=2,
				dash=(3, 2),
			)

	def draw_vel(self):
		if not hasattr(self, 'vel_canvas') or not hasattr(self, 'notes') or not self.seq:
			return
		if self.lane != 'Velocity':
			self.draw_bends()
			return

		c = self.vel_canvas
		c.delete('all')
		w = c.winfo_width()
		x0 = self.canvas.canvasx(0)
		self.vel_items = {}

		for v in (0, 16, 32, 48, 63):
			y = 77 - v * 60 / 63
			c.create_line(65, y, w, y, fill='#505050')
			c.create_text(59, y, text=str(v), anchor='e', fill='#dddddd', font=('TkDefaultFont', 8))

		for i, n in enumerate(self.notes):
			x = 65 + n.tick * self.scale - x0
			if x < 65 or x > w:
				continue

			v = self.vel_value(i)
			if self.vel_drag is not None:
				v = self.vel_drag.get(i, v)
			y = 77 - v * 60 / 63
			item = c.create_rectangle(
				x,
				y,
				x + max(4, min(9, self.scale * 4)),
				78,
				fill='#fff5b0' if i in self.selection else self.track_fill(int(self.track.get()), True),
				outline='',
			)
			self.vel_items[item] = i
			c.create_rectangle(
				x - 2,
				y - 3,
				x + 5,
				y + 3,
				fill='#fff5b0' if i in self.selection else '#eeeeee',
				outline='',
				tags=('handle', str(i)),
			)

		c.create_rectangle(0, 0, 64, 15, fill=self.lane_color(), outline='')
		c.create_text(4, 8, text='Velocity', anchor='w', fill='white', font=('TkDefaultFont', 9, 'bold'))
		self.draw_lane_box()

	def vel_hit(self, e):
		if e.x < 65:
			return None
		hits = [(i, x, y) for i, x, y in self.lane_handles() if x >= 65 and abs(x - e.x) <= 7 and abs(y - e.y) <= 8]
		return min(hits, key=lambda p: (p[1] - e.x) ** 2 + (p[2] - e.y) ** 2)[0] if hits else None

	def vel_start(self, e):
		if self.lane != 'Velocity':
			self.bend_start(e)
			return
		if not self.seq or self.is_playing() or e.x < 65:
			return

		i = self.vel_hit(e)
		if i is None:
			return

		if i not in self.selection:
			self.set_selection({i})
		values = {j: self.vel_value(j) for j in self.selection}
		self.vel_drag = dict(values)
		self.lane_drag_base = (e.y, values)
		self.draw_vel()

	def vel_double(self, e):
		if self.lane != 'Velocity':
			self.bend_start(e)
			return 'break'
		if not self.seq or self.is_playing():
			return 'break'

		i = self.vel_hit(e)
		if i is None:
			return 'break'

		self.vel_drag = None
		self.lane_drag_base = None
		if i not in self.selection:
			self.set_selection({i})
		values = {j: self.vel_value(j) for j in self.selection}
		current = values[i]
		prompt = f'Current Volume: {current} / 63'

		if len(values) > 1:
			prompt += f'\nSelected Notes: {len(values)}'
			if len(set(values.values())) > 1:
				prompt += f' (Volumes: {min(values.values())} - {max(values.values())})'

		value = simpledialog.askinteger(
			'Set Volume',
			prompt + '\n\nNew Volume (0-63):',
			initialvalue=current,
			minvalue=0,
			maxvalue=63,
			parent=self.root,
		)

		if value is not None and not self.is_playing():
			self.commit({j: {'velocity': value} for j, v in values.items() if v != value})
		self.draw_vel()
		self.canvas.focus_set()
		return 'break'

	def vel_motion(self, e):
		if self.lane_box is not None:
			self.lane_box_drag(e)
			return 'break'
		if self.lane != 'Velocity':
			self.bend_motion(e)
			return
		if self.vel_drag is None or self.is_playing():
			return

		origin, values = self.lane_drag_base
		step = int(self.lane_snap.get())
		delta = round((origin - e.y) * 63 / 60 / step) * step
		self.vel_drag = {i: max(0, min(63, v + delta)) for i, v in values.items()}
		self.draw_vel()

	def vel_release(self, e):
		if self.lane_box is not None:
			self.lane_box_drag(e)
			self.lane_box = None
			self.draw_vel()
			self.canvas.focus_set()
			return 'break'

		if self.lane != 'Velocity':
			self.bend_release(e)
			return
		if self.vel_drag is None:
			return

		self.vel_motion(e)
		original = self.lane_drag_base[1]
		edits = {i: {'velocity': v} for i, v in self.vel_drag.items() if v != original[i]}
		self.vel_drag = None
		self.lane_drag_base = None

		if not self.is_playing() and edits:
			self.commit(edits)
			self.audition()
		self.draw_vel()
		self.canvas.focus_set()

	def set_track_vol(self, t, percent):
		if self.is_playing():
			return
		old = self.seq.bytes()
		selected = set(self.selection)
		self.seq.scale_volume(t, percent)
		self.record_edit(old)
		self.refresh(selection=selected)

	def sync_mixer(self):
		if self.mixer_window is None or not self.seq:
			return
		for t, (var, label, slider) in self.vol_ctrls.items():
			profile = self.seq.vol_profile(t)
			peak = max(profile.values(), default=0)
			var.set(peak)
			label.configure(text=str(peak) if profile else 'N/A')
			slider.state(['disabled'] if self.is_playing() or not profile else ['!disabled'])

	def vol_release(self, t, var):
		if self.is_playing():
			self.sync_mixer()
			return

		def change():
			value = round(var.get())
			old = self.seq.bytes()
			profile = self.seq.vol_profile(t)
			peak = max(profile.values(), default=0)
			if value == peak:
				return

			# keep the last nonzero profile for restoring a muted fader
			if peak:
				self.vol_refs[t] = profile
			self.seq.set_peak_vol(t, value, self.vol_refs.get(t))
			self.record_edit(old)
			self.refresh(selection=set(self.selection))
			self.status.set(f'Track {t}: native master volume peak {value}/127.')

		self.safe(change)
		self.sync_mixer()


	# ----------------------------------------------------
	# Canvas and Playback
	# ----------------------------------------------------
	def scroll_x(self, sb, a, b):
		sb.set(a, b)
		self.draw_snap_grid()
		self.pos_pitch_labels()
		self.draw_vel()

	def pos_pitch_labels(self):
		if not hasattr(self, 'canvas'):
			return
		c = self.canvas
		x = c.canvasx(0)

		for bg, label, y in self.pitch_labels:
			c.coords(bg, x, y, x + 65, y + self.row_height)
			c.coords(label, x + 5, y + self.row_height / 2)
		c.tag_raise('pitch_gutter')

	def scroll_y(self, sb, a, b):
		sb.set(a, b)
		self.pos_markers()

	def pos_markers(self):
		if not hasattr(self, 'canvas'):
			return
		for item, x, y in self.marker_labels + getattr(self, 'inst_labels', []):
			self.canvas.coords(item, x, self.canvas.canvasy(0) + y)

	def loop_changed(self):
		self.save_settings()
		if self.seq:
			self.draw_transport()

	def draw_transport(self):
		c = self.canvas
		c.delete('transport')
		self.marker_labels = []
		height = 128 * self.row_height

		if self.loop_markers:
			for tick, label in zip(self.loop_markers, ('LOOP START', 'LOOP END')):
				x = 65 + tick * self.scale
				c.create_line(x, 0, x, height, fill='#f5b65c', width=2, dash=(6, 3), tags='transport')
				item = c.create_text(
					x + 4,
					0,
					text=label,
					anchor='nw',
					fill='#ffd18a',
					font=('TkDefaultFont', 9, 'bold'),
					tags='transport',
				)
				self.marker_labels.append((item, x + 4, 7))

		if self.looping.get():
			for tick, label in zip(self.repeat_range(), ('PREVIEW LOOP START', 'PREVIEW LOOP END')):
				x = 65 + tick * self.scale
				c.create_line(x, 0, x, height, fill='#87dcff', width=1, dash=(3, 3), tags='transport')
				item = c.create_text(
					x + 4,
					0,
					text=label,
					anchor='nw',
					fill='#87dcff',
					font=('TkDefaultFont', 9, 'bold'),
					tags='transport',
				)
				self.marker_labels.append((item, x + 4, 43))

		self.playhead_shadow = c.create_line(65, 0, 65, height, fill='#171717', width=4, tags='transport')
		self.playhead_item = c.create_line(65, 0, 65, height, fill='#ffffff', width=2, tags='transport')
		self.update_playhead(self.playhead)

	def update_playhead(self, tick, follow=False):
		self.playhead = max(0., min(float(tick), self.song_end))
		x = 65 + self.playhead * self.scale
		c = self.canvas

		if hasattr(self, 'playhead_item'):
			c.coords(self.playhead_item, x, 0, x, 128 * self.row_height)
			c.coords(self.playhead_shadow, x, 0, x, 128 * self.row_height)
			self.pos_markers()
			c.tag_raise('transport')
			c.tag_raise('pitch_gutter')

		if follow and self.follow.get() and (x < c.canvasx(0) or x > c.canvasx(c.winfo_width() - 25)):
			region = list(map(float, c.cget('scrollregion').split()))
			c.xview_moveto(max(0, (x - 80) / region[2]))
		bounds = f'{self.loop_markers[0]:,}-{self.loop_markers[1]:,}' if self.loop_markers else 'None'
		self.sync_inst()
		self.seq_size = len(self.seq.data) if self.seq else 0
		self.update_cap()
		self.transport_text.set(f'Frames: {int(self.playhead):,} / {self.song_end:,}     |     Loop Range: {bounds}')

		self.draw_seek_bar()
		self.refresh_vib()

	def seek_click(self, e):
		if not self.seq or self.drag or self.box or e.x < 65:
			return 'break'
		self.seek(self.tick_at(e))
		return 'break'

	def rewind(self):
		self.seek(0)
		self.canvas.xview_moveto(0)
		self.pos_pitch_labels()
		self.draw_vel()

	def seek(self, tick):
		if not self.seq:
			return
		running = self.is_playing()
		self.halt_audio()
		self.update_playhead(tick)

		if running:
			self.play_origin = self.playhead
			self.play(resume=True)

	def play(self, resume=False):
		if not self.seq or not self.synth:
			raise ValueError('Oops. Open a sequence and load a SoundFont first.')
		if self.drag or self.box:
			self.cancel_drag()
		self.pan_end()
		self.background = None
		self.right_action = None
		self.halt_audio()

		if self.playhead >= self.song_end:
			self.update_playhead(0)
			
		# use the same global tempo map as the ctrl preview
		clock = self.pitch_clock
		loop_start, loop_end = self.repeat_range()
		if self.looping.get() and self.playhead >= loop_end:
			self.update_playhead(loop_start)
		origin = self.playhead
		origin_ms = clock.ms(origin)

		if not resume:
			self.play_origin = origin
		self.vel_drag = None
		self.bend_drag = None
		self.bend_group.clear()
		self.lane_box = None
		self.lane_drag_base = None

		self.draw_vel()
		for _, _, slider in self.vol_ctrls.values():
			slider.state(['disabled'])
		queue = []
		self.synth.program_select(METRO_CH, self.sfid, 0, METRO_PROG)
		self.synth.cc(METRO_CH, 7, self.metro_vol)
		first_beat = self.beat_origin + max(
			0,
			math.ceil((origin - self.beat_origin) / BEAT_TICKS),
		) * BEAT_TICKS

		for tick in range(first_beat, self.song_end, BEAT_TICKS):
			heapq.heappush(queue, (clock.ms(tick), 2, tick, None))
			heapq.heappush(queue, (clock.ms(tick) + 90, 3, tick, None))
		for i, n in enumerate(self.all_notes):
			if not 0 <= n.pitch <= 127 or not n.velocity:
				continue
			end = n.tick + max(1, n.duration)
			if end <= origin:
				continue
				
			# retrigger held notes on seek
			heapq.heappush(queue, (clock.ms(max(origin, n.tick)), 1, i, n))
			heapq.heappush(queue, (clock.ms(end), 0, i, n))

		for t, events in self.mix_lines.items():
			apply_mix(self.synth, t - 1, mix_at(events, origin))
			for j, (tick, state) in enumerate(events):
				if tick > origin:
					heapq.heappush(queue, (clock.ms(tick), -1, j * 16 + t, (t, state)))

		start = time.monotonic()
		active = self.live_notes
		programs = {}
		for t, pm in self.pitch_maps.items():
			pm.apply(self.synth, t - 1, origin_ms, True)

		def step():
			elapsed = origin_ms + (time.monotonic() - start) * 1000
			end_ms = clock.ms(loop_end if self.looping.get() else self.song_end)

			while queue and queue[0][0] <= min(elapsed, end_ms):
				event_ms, on, i, n = heapq.heappop(queue)
				if on == 2:
					if event_ms < end_ms and self.metro_on:
						self.synth.noteoff(METRO_CH, METRO_PITCH)
						self.synth.noteon(METRO_CH, METRO_PITCH, 100)
					continue

				if on == 3:
					self.synth.noteoff(METRO_CH, METRO_PITCH)
					continue
				if on == -1:
					t, state = n
					apply_mix(self.synth, t - 1, state)
					continue

				ch = n.track - 1
				key = (ch, n.pitch)
				if on and self.looping.get() and event_ms >= end_ms:
					continue

				if on and n.track not in self.muted:
					if programs.get(ch) != (n.bank, n.program):
						self.synth.program_select(ch, self.sfid, n.bank, n.program)
						programs[ch] = (n.bank, n.program)
					self.pitch_maps[n.track].apply(self.synth, ch, event_ms)
					self.synth.noteon(ch, n.pitch, n.velocity)
					active[key] = i
				elif not on and active.get(key) == i:
					self.synth.noteoff(ch, n.pitch)
					active.pop(key, None)

			for t, pm in self.pitch_maps.items():
				pm.apply(self.synth, t - 1, min(elapsed, end_ms))
			self.update_playhead(clock.tick(min(elapsed, end_ms)), follow=True)

			if elapsed < end_ms:
				self.job = self.root.after(10, step)
			else:
				self.job = None
				if self.looping.get():
					self.update_playhead(loop_start)
					self.job = self.root.after(1, lambda: self.play(resume=True))
				else:
					self.stop()

		step()

	def repeat_range(self):
		bounds = [loop_bounds(self.seq.timeline(t)[1]) for t in self.seq.pointers]
		
		# repeat the last full loop, not the finite intro tracks
		active_bounds = {b for b in bounds if b}
		if len(active_bounds) == 1 and not all(bounds):
			a, b = next(iter(active_bounds))
			end = b + (b - a)
			if all(l is None or l == end for l in self.track_ends.values()):
				return b, end

		periods = {b[1] - b[0] for b in bounds if b}
		if periods and all(bounds) and all(max(periods) % p == 0 for p in periods):
			period = max(periods)
			end = min(self.track_ends.get(t) or self.song_end for t in self.seq.pointers)
			if end >= period:
				return end - period, end

		return 0, self.song_end

	def stop(self, keep_pos=False):
		self.scrub = None
		self.seeking_bar = False
		self.seekbar_resume = False
		self.halt_audio()

		if self.play_origin is not None:
			origin = self.playhead if keep_pos else self.play_origin
			self.play_origin = None
			self.update_playhead(origin, follow=True)

		self.sync_mixer()
		self.sync_inst()

	def halt_audio(self):
		self.cancel_audition()
		if self.job is not None:
			self.root.after_cancel(self.job)
			self.job = None
		if self.synth:
			self.synth.noteoff(METRO_CH, METRO_PITCH)
			for ch in range(16):
				for p in range(128):
					self.synth.noteoff(ch, p)

		self.live_notes.clear()
		if self.seq:
			self.sync_inst()

	def close(self):
		self.save_settings()
		self.stop()
		if self.check_job is not None:
			self.root.after_cancel(self.check_job)
		if self.synth:
			self.synth.delete()
			self.synth = None

		self.clear_temp_sf()
		self.root.destroy()
if __name__ == '__main__':
	root = tk.Tk()
	app = Editor(root)
	root.after_idle(lambda: app.safe(app.startup))
	root.mainloop()
