# Khantabile by jay_ts
# MIDI import setup

import json
from pathlib import Path
import tkinter as tk
from tkinter import ttk, simpledialog, messagebox, filedialog

from instruments import NAMES
from midi_import import Mapping, convert_midi, voices
from tracks import MAX_TRACKS


MODES = {
	'Split chords into separate tracks': 'split',
	'Require monophonic MIDI': 'strict',
	'Simplify to one voice per part': 'simplify',
}


class PartDialog(simpledialog.Dialog):
	def __init__(self, parent, part, mapping):
		self.part = part
		self.mapping = mapping
		super().__init__(parent, 'MIDI Track Mapping')

	def body(self, frame):
		p = self.part
		m = self.mapping or Mapping(p.instrument, pitch_shift=p.pitch_shift)
		ttk.Label(frame, text=f'{p.label} | MIDI channel {p.channel + 1}').grid(row=0, column=0, columnspan=2, sticky='w', pady=(0, 8))
		self.enabled = tk.BooleanVar(value=self.mapping is not None)
		ttk.Checkbutton(frame, text='Include this part', variable=self.enabled).grid(row=1, column=0, columnspan=2, sticky='w')
		ttk.Label(frame, text='HFTF instrument').grid(row=2, column=0, sticky='w')
		self.instrument = ttk.Combobox(frame, state='readonly', width=28,
			values=[f'{i:02d} - {NAMES[i]}' for i in NAMES])
		self.instrument.grid(row=2, column=1, sticky='ew', pady=4)
		self.instrument.current(list(NAMES).index(m.instrument))

		self.fields = []
		for row, (label, value, lo, hi) in enumerate((
			('Volume (%)', m.volume, 0, 200),
			('Pitch shift (semitones)', m.pitch_shift, -127, 127),
			('Velocity (%)', m.velocity, 0, 200),
		), 3):
			ttk.Label(frame, text=label).grid(row=row, column=0, sticky='w', padx=(0, 10))
			field = ttk.Spinbox(frame, from_=lo, to=hi, width=10)
			field.set(str(value))
			field.grid(row=row, column=1, sticky='w', pady=3)
			self.fields.append((field, lo, hi))

		return self.instrument

	def validate(self):
		if not self.enabled.get():
			self.choice = None
			return True
		try:
			values = [int(f.get()) for f, _, _ in self.fields]
			if any(not lo <= v <= hi for v, (_, lo, hi) in zip(values, self.fields)):
				raise ValueError
			self.choice = Mapping(list(NAMES)[self.instrument.current()], *values)
			return True
		except (ValueError, IndexError):
			messagebox.showerror('MIDI Track Mapping', 'Enter values inside the displayed ranges.', parent=self)
			return False

	def apply(self):
		# a skipped part is different from cancel
		self.result = (self.choice,)


class MidiImportDialog(simpledialog.Dialog):
	def __init__(self, parent, song, filename, header=0, replacing=False):
		self.song = song
		self.filename = filename
		self.header = header
		self.replacing = replacing
		self.mappings = [Mapping(p.instrument, pitch_shift=p.pitch_shift) for p in song.parts]

		# calculate channel counts once for the mapping list
		self.counts = []
		for p in song.parts:
			try:
				count = len(voices(p, 'split')[0])
			except ValueError:
				count = MAX_TRACKS + 1
			self.counts.append(count)

		super().__init__(parent, 'Import MIDI')

	def body(self, frame):
		ttk.Label(frame, text=self.filename, font=('TkDefaultFont', 11, 'bold')).pack(anchor='w')
		bpm = 60000000 / self.song.tempos[0]
		ttk.Label(frame, text=f'{len(self.song.parts)} MIDI parts | {bpm:.2f} BPM | {self.song.end:,} native ticks | {self.song.ppqn} MIDI PPQN').pack(anchor='w', pady=(2, 8))
		options = ttk.Frame(frame)
		options.pack(fill='x', pady=(0, 8))
		ttk.Label(options, text='Polyphony:').pack(side='left')
		self.mode = ttk.Combobox(options, state='readonly', values=list(MODES), width=34)
		self.mode.current(0)
		self.mode.pack(side='left', padx=6)
		self.mode.bind('<<ComboboxSelected>>', lambda e: self.update_count())
		self.loop = tk.BooleanVar(value=False)
		ttk.Checkbutton(options, text='Loop entire song', variable=self.loop).pack(side='right')

		table = ttk.Frame(frame)
		table.pack(fill='both', expand=True)
		columns = ('source', 'midi', 'notes', 'voices', 'instrument', 'volume', 'pitch', 'velocity')
		self.tree = ttk.Treeview(table, columns=columns, show='headings', height=11, selectmode='extended')
		for col, title, width in zip(columns,
			('MIDI track', 'Ch / Program', 'Notes', 'Voices', 'HFTF instrument', 'Vol %', 'Pitch', 'Vel %'),
			(150, 105, 55, 60, 170, 55, 55, 55)):
			self.tree.heading(col, text=title)
			self.tree.column(col, width=width, minwidth=40, stretch=col in ('source', 'instrument'), anchor='w' if col in ('source', 'midi', 'instrument') else 'center')
		scroll = ttk.Scrollbar(table, orient='vertical', command=self.tree.yview)
		self.tree.configure(yscrollcommand=scroll.set)
		self.tree.pack(side='left', fill='both', expand=True)
		scroll.pack(side='right', fill='y')
		self.tree.tag_configure('skip', foreground='#888888')

		for i in range(len(self.song.parts)):
			self.tree.insert('', 'end', iid=str(i))
			self.update_row(i)
		self.tree.selection_set('0')
		self.tree.focus('0')
		self.tree.bind('<Double-1>', lambda e: self.edit_part())

		buttons = ttk.Frame(frame)
		buttons.pack(fill='x', pady=8)
		ttk.Button(buttons, text='Edit Selected Part...', command=self.edit_part).pack(side='left')
		ttk.Button(buttons, text='Skip Selected', command=lambda: self.include(False)).pack(side='left', padx=4)
		ttk.Button(buttons, text='Include Selected', command=lambda: self.include(True)).pack(side='left')
		ttk.Button(buttons, text='Load Mapping...', command=self.load_mapping).pack(side='right')
		ttk.Button(buttons, text='Save Mapping...', command=self.save_mapping).pack(side='right', padx=4)

		self.summary = tk.StringVar()
		ttk.Label(frame, textvariable=self.summary).pack(anchor='w')
		ttk.Label(frame, text='Double-click a part to edit its instrument, volume, pitch and velocity.', wraplength=720).pack(anchor='w', pady=(4, 0))
		self.update_count()
		return self.tree

	def buttonbox(self):
		box = ttk.Frame(self)
		box.pack(pady=(0, 10))
		ttk.Button(box, text='Import', width=12, command=self.ok).pack(side='left', padx=5)
		ttk.Button(box, text='Cancel', width=12, command=self.cancel).pack(side='left', padx=5)
		self.bind('<Escape>', self.cancel)

	def update_row(self, i):
		p = self.song.parts[i]
		m = self.mappings[i]
		midi = f'{p.channel + 1} / ' + (f'Drum {p.drum}' if p.drum is not None else f'GM {p.program + 1}')
		count = self.counts[i]
		self.tree.item(str(i), values=(p.label, midi, len(p.notes),
			'16+' if count > MAX_TRACKS else count,
			f'{m.instrument:02d} - {NAMES[m.instrument]}' if m else 'Skipped',
			m.volume if m else '', m.pitch_shift if m else '', m.velocity if m else ''),
			tags=() if m else ('skip',))

	def update_count(self):
		mode = MODES[self.mode.get()]
		enabled = [i for i, m in enumerate(self.mappings) if m is not None]
		total = len(enabled) if mode == 'simplify' else sum(self.counts[i] for i in enabled)
		if not enabled:
			info = 'Select at least one part.'
		elif mode == 'strict' and any(self.counts[i] > 1 for i in enabled):
			info = 'Oops. Overlapping notes detected. Choose split or simplify.'
		elif total > MAX_TRACKS:
			info = f'{total}+ tracks needed' if any(self.counts[i] > MAX_TRACKS for i in enabled) and mode != 'simplify' else f'{total} tracks needed'
			info += f' (max {MAX_TRACKS}). Skip parts or simplify.'
		else:
			info = f'{total}/{MAX_TRACKS} tracks | {len(enabled)} included parts.'
		if mode == 'simplify':
			info += ' Chords may lose notes and overlapping notes may be shortened.'
		self.summary.set(info)

	def edit_part(self):
		selected = self.tree.selection()
		if len(selected) != 1:
			messagebox.showinfo('MIDI Track Mapping', 'Select one part to edit.', parent=self)
			return
		i = int(selected[0])
		result = PartDialog(self, self.song.parts[i], self.mappings[i]).result
		if result is not None:
			self.mappings[i] = result[0]
			self.update_row(i)
			self.update_count()

	def include(self, enabled):
		for s in self.tree.selection():
			i = int(s)
			p = self.song.parts[i]
			self.mappings[i] = (self.mappings[i] or Mapping(p.instrument, pitch_shift=p.pitch_shift)) if enabled else None
			self.update_row(i)
		self.update_count()

	def keys(self):
		return [[p.track, p.channel, p.program, p.drum] for p in self.song.parts]

	def save_mapping(self):
		path = filedialog.asksaveasfilename(parent=self, title='Save MIDI mapping',
			defaultextension='.json', filetypes=[('MIDI mapping', '*.json')])
		if not path:
			return
		try:
			data = {'version': 1, 'parts': self.keys(), 'mode': MODES[self.mode.get()], 'loop': self.loop.get(),
				'mapping': [vars(m) if m is not None else None for m in self.mappings]}
			Path(path).write_text(json.dumps(data, indent='\t'), encoding='utf8')
		except (OSError, ValueError) as e:
			messagebox.showerror('Save MIDI mapping', str(e), parent=self)

	def load_mapping(self):
		path = filedialog.askopenfilename(parent=self, title='Load MIDI mapping', filetypes=[('MIDI mapping', '*.json')])
		if not path:
			return
		try:
			with Path(path).open('rb') as f:
				raw = f.read(1024 * 1024 + 1)
			if len(raw) > 1024 * 1024:
				raise ValueError('Oops. Mapping file is too large.')
			data = json.loads(raw)
			if data['version'] != 1 or data['parts'] != self.keys() or len(data['mapping']) != len(self.song.parts):
				raise ValueError('Oops. This mapping does not match the MIDI part layout.')
			mappings = [None if m is None else Mapping(**m) for m in data['mapping']]
			for m in mappings:
				if m is not None and (any(type(v) is not int for v in vars(m).values()) or m.instrument not in NAMES
					or not 0 <= m.volume <= 200 or not -127 <= m.pitch_shift <= 127 or not 0 <= m.velocity <= 200):
					raise ValueError('Oops. Invalid MIDI mapping values.')
			mode = next(k for k, v in MODES.items() if v == data['mode'])
			if type(data['loop']) is not bool:
				raise ValueError('Oops. Invalid loop setting.')
		except (OSError, ValueError, TypeError, KeyError, StopIteration) as e:
			messagebox.showerror('Oops. Load MIDI mapping', str(e) or 'Oops. Invalid mapping file.', parent=self)
			return

		self.mappings = mappings
		self.mode.set(mode)
		self.loop.set(data['loop'])
		for i in range(len(mappings)):
			self.update_row(i)
		self.update_count()

	def validate(self):
		try:
			seq, count, stats = convert_midi(self.song, self.mappings, MODES[self.mode.get()], self.loop.get(), self.header)
		except (ValueError, OverflowError) as e:
			messagebox.showerror('Import MIDI', str(e), parent=self)
			return False

		info = f'Import {count:,} notes into {len(seq.pointers)} tracks ({len(seq.data):,} bytes)?'
		if self.replacing:
			info += '\n\nThis replaces the current song in the editor. You can undo the import. The ROM will not change until you export it.'
		if stats:
			info += '\n\nConversion notices:\n' + '\n'.join(f'{label}: {n:,}' for label, n in stats.items())
		if not messagebox.askyesno('Confirm MIDI Import', info, parent=self):
			return False
		self.converted = seq, count, stats
		return True

	def apply(self):
		self.result = self.converted
