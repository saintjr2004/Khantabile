# Khantabile by jay_ts
# MIDI to native CPS3 conversion
# Borrowed from TigerS-Midi-to-CPS3. Thanks!

from collections import Counter, defaultdict, deque
from dataclasses import dataclass, replace
from pathlib import Path
import heapq
import struct

from core import PPQN, Sequence
from instruments import NAMES
from safety import MAX_BYTES, validate
from structure import MAX_TICKS, Record, encode_track
from tracks import MAX_TRACKS
from transport import BPM_FACTOR, VIB_DEPTH_TABLE, LFO_RATE_TABLE

MAX_MIDI_BYTES = 8 * 1024 * 1024
MAX_MIDI_EVENTS = 100000

GM_FAMILIES = (22, 30, 27, 18, 16, 37, 47, 32, 35, 45, 44, 26, 50, 14, 7, 60)
GM_PATCHES = {2: 24, 3: 25, 4: 24, 5: 25, 16: 27, 17: 28, 19: 56,
	24: 18, 25: 50, 26: 36, 27: 21, 28: 53, 29: 20, 30: 19,
	33: 16, 34: 16, 36: 13, 38: 17, 39: 17, 47: 14,
	48: 37, 49: 47, 52: 46, 54: 46, 55: 12, 56: 32,
	61: 33, 62: 34, 63: 34, 64: 35, 65: 35, 66: 35, 71: 45, 22: 55}
DRUM_PATCHES = {35: 1, 36: 0, 37: 4, 38: 3, 39: 5, 40: 5,
	41: 6, 42: 7, 43: 6, 44: 7, 45: 6, 46: 39, 47: 6, 48: 6,
	49: 8, 50: 6, 51: 15, 52: 8, 53: 15, 54: 9, 55: 8, 56: 10,
	57: 8, 58: 61, 59: 15, 60: 52, 61: 52, 62: 40, 63: 40, 64: 40,
	69: 11, 70: 11, 73: 42, 74: 42, 80: 57, 81: 58}
MOD_RATE = min(range(1, 128), key=lambda i: abs(LFO_RATE_TABLE[i] * 59.599491 / (4 * 65536) - 5))


@dataclass(frozen=True)
class MidiNote:
	tick: int
	end: int
	pitch: int
	velocity: int


@dataclass(frozen=True)
class Part:
	track: int
	channel: int
	program: int
	drum: int | None
	label: str
	notes: tuple
	instrument: int
	pitch_shift: int


@dataclass
class MidiSong:
	parts: list
	tempos: dict
	controls: dict
	end: int
	ppqn: int
	notices: Counter


@dataclass(frozen=True)
class Mapping:
	instrument: int
	volume: int = 100
	pitch_shift: int = 0
	velocity: int = 100


def read_midi(path):
	with Path(path).open('rb') as f:
		data = f.read(MAX_MIDI_BYTES + 1)
	return parse_midi(data)


def parse_midi(data):
	if len(data) > MAX_MIDI_BYTES:
		raise ValueError('Oops. MIDI exceeds the 8 MB import limit.')
	if len(data) < 14 or data[:4] != b'MThd':
		raise ValueError('Oops. Not a standard MIDI file.')
	length, fmt, count, ppqn = struct.unpack_from('>IHHH', data, 4)
	if length < 6 or 8 + length > len(data) or not count:
		raise ValueError('Oops. Invalid MIDI header.')
	if fmt not in (0, 1) or (fmt == 0 and count != 1):
		raise ValueError('Oops. Only MIDI formats 0 and 1 are supported.')
	if not ppqn or ppqn & 0x8000:
		raise ValueError('Oops. SMPTE-timed MIDI files are not supported.')

	names = {}
	events = []
	end = 0
	pos = 8 + length
	budget = MAX_MIDI_EVENTS
	notices = Counter()

	def tick_at(tick):
		return (tick * PPQN * 2 + ppqn) // (2 * ppqn)

	for track in range(count):
		if pos + 8 > len(data) or data[pos:pos + 4] != b'MTrk':
			raise ValueError(f'Oops. Missing MIDI track {track + 1}.')
		size = struct.unpack_from('>I', data, pos + 4)[0]
		pos += 8
		limit = pos + size
		if limit > len(data):
			raise ValueError('Oops. Truncated MIDI track.')

		def byte():
			nonlocal pos
			if pos >= limit:
				raise ValueError('Oops. Truncated MIDI event.')
			v = data[pos]
			pos += 1
			return v

		def vlq():
			v = 0
			for _ in range(4):
				b = byte()
				v = (v << 7) | (b & 127)
				if b < 128:
					return v
			raise ValueError('Oops. Invalid MIDI variable-length value.')

		def payload(n):
			nonlocal pos
			if pos + n > limit:
				raise ValueError('Oops. Truncated MIDI payload.')
			v = data[pos:pos + n]
			pos += n
			return v

		tick = status = 0
		ended = False
		while pos < limit:
			budget -= 1
			if budget < 0:
				raise ValueError('Oops. MIDI exceeds the import event limit.')
			tick += vlq()
			if tick_at(tick) > MAX_TICKS:
				raise ValueError(f'Oops. MIDI exceeds the {MAX_TICKS:,} native tick limit.')
			b = byte()
			if b < 128:
				if not status:
					raise ValueError('Oops. MIDI running status has no preceding channel event.')
				pos -= 1
				b = status

			if b == 0xff:
				status = 0
				kind = byte()
				raw = payload(vlq())
				if kind == 0x2f:
					if raw:
						raise ValueError('Oops. Invalid MIDI end-of-track event.')
					ended = True
					break
				if kind == 3:
					names[track] = ' '.join(raw.decode('utf-8', 'replace').split())[:100]
				elif kind == 0x51:
					if len(raw) != 3 or not int.from_bytes(raw, 'big'):
						raise ValueError('Oops. Invalid MIDI tempo event.')
					events.append((tick, track, 0xff, int.from_bytes(raw, 'big'), 0))
				elif kind in (0x58, 0x59, 0x06):
					notices['Time/key signatures and text markers are not imported'] += 1
			elif b in (0xf0, 0xf7):
				status = 0
				payload(vlq())
				notices['System exclusive events ignored'] += 1
			elif 0x80 <= b < 0xf0:
				status = b
				kind = b & 0xf0
				a = byte()
				v = 0 if kind in (0xc0, 0xd0) else byte()
				if a > 127 or v > 127:
					raise ValueError('Oops. Invalid MIDI channel event.')
				events.append((tick, track, b, a, v))
			else:
				raise ValueError(f'Oops. Unsupported MIDI status 0x{b:02X}.')

		if not ended:
			raise ValueError(f'Oops. MIDI track {track + 1} has no end-of-track event.')
		end = max(end, tick)
		pos = limit

	# channel state is shared across MIDI tracks
	programs = [0] * 16
	pedal = [False] * 16
	active = defaultdict(deque)
	held = [[] for _ in range(16)]
	notes = defaultdict(list)
	tempos = {0: 500000}
	controls = defaultdict(dict)
	wheels = [8192] * 16
	ranges = [[2, 0] for _ in range(16)]
	rpn = [[127, 127] for _ in range(16)]

	def finish(item, off):
		key, start, pitch, velocity = item
		a, b = tick_at(start), tick_at(off)
		if b <= a:
			b = a + 1
			notices['Notes rounded up to one native tick'] += 1
		notes[key].append(MidiNote(a, b, pitch, velocity))

	def control(ch, tick, op, value):
		controls[ch][(tick_at(tick), op)] = value

	def bend(ch, tick):
		raw = round((wheels[ch] - 8192) / 8192 * (ranges[ch][0] + ranges[ch][1] / 100) * 128 / 12)
		if not -128 <= raw <= 127:
			notices['Pitch bends clipped to native range'] += 1
		control(ch, tick, 0xc3, max(-128, min(127, raw)) & 255)

	def release(ch, pitch, tick):
		if not active[ch, pitch]:
			notices['Unmatched note-off events ignored'] += 1
			return
		item = active[ch, pitch].popleft()
		if pedal[ch]:
			held[ch].append(item)
		else:
			finish(item, tick)

	def release_pedal(ch, tick):
		for item in held[ch]:
			finish(item, tick)
		held[ch].clear()

	for tick, track, status, a, v in sorted(events, key=lambda e: (e[0], e[1])):
		if status == 0xff:
			tempos[tick_at(tick)] = a
			continue

		ch, kind = status & 15, status & 0xf0
		if kind == 0x90 and v:
			drum = a if ch == 9 else None
			key = (track, ch, programs[ch] if drum is None else 0, drum)
			active[ch, a].append((key, tick, a, v))
		elif kind in (0x80, 0x90):
			release(ch, a, tick)
		elif kind == 0xc0:
			programs[ch] = a
		elif kind == 0xe0:
			wheels[ch] = a | (v << 7)
			bend(ch, tick)
		elif kind == 0xb0:
			if a in (7, 10, 11):
				control(ch, tick, {7: 0xc6, 10: 0xc7, 11: 0xc8}[a], v)
			elif a == 1:
				depth = min(range(128), key=lambda i: abs(VIB_DEPTH_TABLE[i] - v * 256 / 127))
				control(ch, tick, 0xc5, depth)
				control(ch, tick, 0xe1, MOD_RATE if v else 0)
			elif a == 64:
				pedal[ch] = v >= 64
				if not pedal[ch]:
					release_pedal(ch, tick)
			elif a in (100, 101):
				rpn[ch][101 - a] = v
			elif a in (98, 99):
				rpn[ch] = [127, 127]
				notices['Unsupported MIDI controllers ignored'] += 1
			elif a in (6, 38) and rpn[ch] == [0, 0]:
				ranges[ch][0 if a == 6 else 1] = v
				bend(ch, tick)
			elif a == 121:
				pedal[ch] = False
				release_pedal(ch, tick)
				wheels[ch] = 8192
				rpn[ch] = [127, 127]
				bend(ch, tick)
				control(ch, tick, 0xc5, 0)
				control(ch, tick, 0xe1, 0)
				control(ch, tick, 0xc8, 127)
			elif a in (120, 123):
				for pitch in range(128):
					while active[ch, pitch]:
						if a == 120:
							finish(active[ch, pitch].popleft(), tick)
						else:
							release(ch, pitch, tick)
				if a == 120:
					release_pedal(ch, tick)
			elif a in (0, 32):
				if v:
					notices['MIDI bank selections ignored'] += 1
			else:
				notices['Unsupported MIDI controllers ignored'] += 1
		else:
			notices['Aftertouch events ignored'] += 1

	for queue in active.values():
		for item in queue:
			finish(item, end)
			notices['Unclosed notes ended at the song end'] += 1
	for ch in range(16):
		release_pedal(ch, end)

	parts = []
	for (track, ch, program, drum), ns in sorted(notes.items()):
		label = names.get(track) or f'Track {track + 1}'
		if drum is None:
			inst = GM_PATCHES.get(program, GM_FAMILIES[program // 8])
			shift = 0
		else:
			inst = DRUM_PATCHES.get(drum, 6)
			shift = 60 - drum
		parts.append(Part(track, ch, program, drum, label,
			tuple(sorted(ns, key=lambda n: (n.tick, -n.pitch, n.end))), inst, shift))

	if not parts:
		raise ValueError('Oops. This MIDI contains no notes.')
	end = max(tick_at(end), max(n.end for part in parts for n in part.notes))
	if end > MAX_TICKS:
		raise ValueError('Oops. Rounded MIDI exceeds the native tick limit.')

	return MidiSong(parts, tempos, controls, end, ppqn, notices)


@dataclass(frozen=True)
class MappedNote:
	note: MidiNote
	part: Part
	mapping: Mapping


def mapped_channels(song, mappings):
	# mapping rows arent separate voices
	channels = defaultdict(list)
	for part, mapping in zip(song.parts, mappings):
		if mapping is not None:
			channels[part.channel].extend(MappedNote(n, part, mapping) for n in part.notes)

	return {ch: sorted(ns, key=lambda x: (x.note.tick, -x.note.pitch, x.note.end))
		for ch, ns in sorted(channels.items())}


def peak_voices(notes):
	# an ending note frees its channel at the next onset
	ends = []
	peak = 0
	for item in notes:
		n = item.note
		while ends and ends[0] <= n.tick:
			heapq.heappop(ends)
		heapq.heappush(ends, n.end)
		peak = max(peak, len(ends))

	return peak


def channel_requirements(song, mappings):
	return {ch: peak_voices(ns) for ch, ns in mapped_channels(song, mappings).items()}


def plan_voices(song, mappings, mode):
	channels = mapped_channels(song, mappings)
	requirements = {ch: peak_voices(ns) for ch, ns in channels.items()}
	if not channels:
		raise ValueError('Oops. Select at least one MIDI part to import.')
	if mode == 'strict':
		overlaps = [str(ch + 1) for ch, count in requirements.items() if count > 1]
		if overlaps:
			raise ValueError('Oops. Non-monophonic MIDI channel(s): ' + ', '.join(overlaps) + '. Choose split or simplify.')

	total = len(channels) if mode == 'simplify' else sum(requirements.values())
	# we don't gotta allocate more voices than the UI can ever import
	if total > MAX_TRACKS:
		raise ValueError(f'Oops. Import requires {total} native tracks (max {MAX_TRACKS}). Skip parts or choose simplify.')

	planned = []
	dropped = shortened = 0

	for ch, ns in channels.items():
		voices = []
		if mode == 'simplify':
			voice = []
			for item in ns:
				n = item.note
				if voice and voice[-1].note.tick == n.tick:
					dropped += 1
					continue
				if voice and voice[-1].note.end > n.tick:
					last = voice[-1]
					voice[-1] = replace(last, note=replace(last.note, end=n.tick))
					shortened += 1
				voice.append(item)
			voices.append(voice)
		else:
			for item in ns:
				free = [v for v in voices if v[-1].note.end <= item.note.tick]
				if free:
					# same instrument first so we dont switch for no reason
					voice = min(free, key=lambda v: (v[-1].mapping.instrument != item.mapping.instrument,
						v[-1].mapping.volume != item.mapping.volume))
				else:
					voice = []
					voices.append(voice)
				voice.append(item)

		planned.extend((ch, voice) for voice in voices)

	return planned, dropped, shortened


def voice_records(song, ch, notes):
	# program changes happen just before the note using the new instrument
	mapping = notes[0].mapping
	instrument = mapping.instrument
	records = [Record(0, bytes((0xc2, 0))), Record(0, bytes((0xc4, instrument)))]

	state = {(0, 0xc6): 100, (0, 0xc7): 64, (0, 0xc8): 127}
	state.update(song.controls.get(ch, {}))
	controls = defaultdict(dict)
	for (tick, op), value in state.items():
		controls[tick][op] = value

	onsets = {item.note.tick: item for item in notes}
	previous = {}
	volume = 100
	for tick in sorted(controls.keys() | onsets.keys()):
		item = onsets.get(tick)
		if item is not None:
			mapping = item.mapping
			if mapping.instrument != instrument:
				instrument = mapping.instrument
				records.append(Record(tick, bytes((0xc4, instrument))))

		# keep the midi volume separate from this instrument's volume multiplier
		changes = dict(controls.get(tick, {}))
		volume = changes.pop(0xc6, volume)
		changes[0xc6] = min(127, round(volume * mapping.volume / 100))
		for op, value in sorted(changes.items()):
			if previous.get(op) != value:
				records.append(Record(tick, bytes((op, value))))
				previous[op] = value

		if item is None:
			continue

		n = item.note
		pitch = n.pitch + mapping.pitch_shift
		if not 0 <= pitch <= 127:
			raise ValueError(f'Oops. A pitch shift from {item.part.label} puts a note outside 0-127.')
		if n.end - n.tick > 65535:
			raise ValueError(f'Oops. A note from {item.part.label} is longer than 65,535 native ticks.')
		velocity = min(63, max(0 if mapping.velocity == 0 else 1,
			round(n.velocity * 63 / 127 * mapping.velocity / 100)))
		records.append(Record(tick, bytes((0x80 | velocity,)), pitch, n.end - n.tick))

	return records


def convert_midi(song, mappings, mode='split', loop=False, header=0):
	if mode not in ('strict', 'split', 'simplify') or len(mappings) != len(song.parts):
		raise ValueError('Oops. Invalid MIDI import options.')
	if not 0 <= header < 128:
		raise ValueError('Oops. Invalid native sequence header.')

	stats = Counter(song.notices)
	for part, mapping in zip(song.parts, mappings):
		if mapping is None:
			stats['Notes skipped by track selection'] += len(part.notes)
			continue
		if mapping.instrument not in NAMES or not 0 <= mapping.volume <= 200 or not 0 <= mapping.velocity <= 200 or not -127 <= mapping.pitch_shift <= 127:
			raise ValueError('Oops. Invalid instrument, volume, pitch shift or velocity.')

	planned, dropped, shortened = plan_voices(song, mappings, mode)
	if dropped:
		stats['Chord notes dropped'] += dropped
	if shortened:
		stats['Overlapping notes shortened'] += shortened

	tempos = []
	for tick, us in sorted(song.tempos.items()):
		value = round(60000000 / us / BPM_FACTOR)
		if not 1 <= value <= 65535:
			raise ValueError('Oops. MIDI tempo is outside the native range.')
		tempos.append(Record(tick, bytes([0xc1]) + value.to_bytes(2, 'big')))

	data = bytearray(33)
	data[0] = header
	note_count = 0
	for t, (ch, notes) in enumerate(planned):
		records = voice_records(song, ch, notes)
		# write global tempo on the first channel only
		if t == 0:
			records = tempos + records

		note_count += len(notes)
		if loop:
			records = [r for r in records if r.tick < song.end]
		records.sort(key=lambda r: r.tick)
		struct.pack_into('>H', data, 1 + 2 * t, len(data))
		data.extend(encode_track(records, song.end, 0 if loop else None))
		if len(data) > MAX_BYTES:
			raise ValueError('Oops. Converted sequence exceeds the 65,535 byte limit.')

	report = validate(data).require()
	if report.warnings:
		stats['Native validation warnings (see Edit > Validate Song)'] = len(report.warnings)
	return Sequence(data), note_count, stats
