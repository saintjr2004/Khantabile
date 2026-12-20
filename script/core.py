# Khantabile by jay_ts
# CPS3 Sequence Reader
# Borrowed from VGMTrans 1.3 CPS2TrackV2.cpp. Thanks!

from dataclasses import dataclass
import struct
from collections import defaultdict
from bisect import bisect_left, bisect_right

PPQN = 48
NAMES = {
	0xc1: 'Tempo',
	0xc2: 'Bank',
	0xc3: 'Pitch bend',
	0xc4: 'Instrument',
	0xc5: 'Vibrato',
	0xc6: 'Master volume',
	0xc7: 'Pan',
	0xc8: 'Secondary Vol.',
	0xc9: 'Portamento',
	0xce: 'Jump',
	0xdd: 'Transpose',
	0xe0: 'LFO reset',
	0xe1: 'LFO rate',
	0xe2: 'Tremolo',
	0xe7: 'Fine tune',
	0xe8: 'Meta',
	0xff: 'End',
}
LENS = {
	**dict.fromkeys(range(0xc2, 0xca), 1),
	0xc1: 2, 0xca: 0, 0xcb: 0, 0xcc: 3, 0xcd: 0, 0xce: 2,
	**dict.fromkeys(range(0xd0, 0xd4), 0),
	**dict.fromkeys(range(0xd4, 0xd8), 1),
	**dict.fromkeys(range(0xd8, 0xdc), 2),
	**dict.fromkeys(range(0xdc, 0xe4), 1),
	0xe4: 2, 0xe5: 2, 0xe6: 1, 0xe7: 1, 0xe8: 2, 0xff: 0,
}


# ----------------------------------------------------
# Pattern Compression
# ----------------------------------------------------
def compress_runs(tokens, masks=None):

	"""
    Compress adjacent identical event runs using a finite native loop.
    Reused native loop blocks can reserve their existing slots via masks.
    A bounded search keeps editing responsive. Not super optimal though.
    """
	
	out = bytearray()
	i = 0
	size = len(tokens)
	masks = masks or [0] * size

	while i < size:
		best = (0, 0, 0, 0)
		for width in range(1, min(256, (size - i) // 2) + 1):
			if tokens[i] != tokens[i + width]:
				continue
			pattern = tokens[i:i + width]
			if pattern != tokens[i + width:i + 2 * width]:
				continue

			count = 2
			while count < 255 and i + (count + 1) * width <= size and tokens[i + count * width:i + (count + 1) * width] == pattern:
				count += 1
			used = 0

			for mask in masks[i:i + width]:
				used |= mask
			slot = next((k for k in reversed(range(4)) if not used & (1 << k)), None)
			saved = (count - 1) * sum(map(len, pattern)) - 3

			if slot is not None and saved > best[0]:
				best = (saved, width, count, slot)

		if best[0] > 0:
			_, width, count, slot = best
			out.append(0xd0 + slot)
			out.extend(b''.join(tokens[i:i + width]))
			out.extend((0xd4 + slot, count - 1))
			i += width * count
		else:
			out.extend(tokens[i])
			i += 1

	return bytes(out)


# ----------------------------------------------------
# Controller Segments
# ----------------------------------------------------
def ctrl_segments(notes, points, starts, terminal):
	boundaries = sorted({t for n in notes for t in (n.tick, n.tick + max(1, n.duration))})
	points = sorted(points, key=lambda p: p[0])
	ticks = [p[0] for p in points]
	segments = []

	for start in sorted(set(starts)):
		if start >= terminal:
			continue
		i = bisect_right(boundaries, start)
		j = bisect_right(ticks, start)
		end = min(boundaries[i] if i < len(boundaries) else terminal,
			ticks[j] if j < len(ticks) else terminal, terminal)
		k = bisect_right(ticks, end)
		segments.append((start, end, points[k - 1][2] if k else 0))

	return segments


# ----------------------------------------------------
# Native Events and Note Classes
# ----------------------------------------------------
@dataclass(frozen=True)
class Event:
	offset: int
	raw: bytes
	kind: str
	value: int = 0
	duration: int = 0

@dataclass(frozen=True)
class Note:
	track: int
	offset: int
	tick: int
	pitch: int
	duration: int
	velocity: int
	bank: int
	program: int


# ----------------------------------------------------
# Sequence Reader and Edits
# ----------------------------------------------------

# native values that the editor can safely expose
CTRL_LIMITS = {0xc1: (1, 65535), 0xc2: (0, 0), 0xc3: (-128, 127),
				0xc4: (0, 61), 0xc5: (0, 127), 0xc6: (0, 127),
				0xc7: (0, 127), 0xc8: (0, 127), 0xc9: (0, 255),
				0xdd: (-128, 127), 0xe0: (0, 1), 0xe1: (0, 127),
				0xe2: (0, 127), 0xe7: (-128, 127)}
CTRL_DEFAULTS = {0xc7: 64, 0xc8: 64, 0xe7: 64}
# copy sound controls without changing the destination instrument
COPY_CONTROLS = (0xc3, 0xc5, 0xc6, 0xc7, 0xc8, 0xc9, 0xe1, 0xe2, 0xe7)


def copy_note_controls(notes, trace):
	# save the state at each note and any points within it
	points = {op: [] for op in COPY_CONTROLS}
	for tick, event in trace:
		if event.raw[0] in points:
			points[event.raw[0]].append((tick, event.raw))
	point_ticks = {op: [t for t, _ in entries] for op, entries in points.items()}
	out = []
	for n in notes:
		end = n.tick + max(1, n.duration)
		changes = []
		for op, entries in points.items():
			ticks = point_ticks[op]
			i = bisect_right(ticks, n.tick)
			j = bisect_left(ticks, end)
			initial = entries[i - 1][1] if i else bytes((op, CTRL_DEFAULTS.get(op, 0)))
			changes.append((0, initial))
			changes.extend((t - n.tick, raw) for t, raw in entries[i:j])
		out.append(tuple(sorted(changes, key=lambda x: x[0])))
	return out


class Sequence:
	def __init__(self, data):
		self.data = bytearray(data)
		if len(data) < 33 or data[0] & 128:
			raise ValueError('Oops. Invalid sequence header')

		self.pointers = {i + 1: p for i, p in enumerate(struct.unpack('>16H', data[1:33])) if p}
		if not self.pointers or any(not 33 <= p < len(data) for p in self.pointers.values()):
			raise ValueError('Oops. Invalid pointers')

	def event(self, p):
		b = self.data
		start = p

		def get():
			nonlocal p
			if not 0 <= p < len(b):
				raise ValueError(f'Oops. Truncated event at {start:X}')

			v = b[p]
			p += 1
			return v

		op = get()
		value = duration = 0

		if op < 128:
			kind = 'Rest'
			value = op
			while p < len(b) and b[p] < 128:
				value = (value << 7) | get()
		elif op < 192:
			kind = 'Note'
			value = get() & 127

			for _ in range(5):
				v = get()
				duration = (duration << 7) | (v & 127)
				if v < 128:
					break
			else:
				raise ValueError('Oops. Oversized duration')
		else:
			if op not in LENS:
				raise ValueError(f'Oops. Unsupported opcode {op:02X} at {start:X}')
			kind = NAMES.get(op, 'Loop' if 0xd0 <= op <= 0xdb else f'Unknown {op:02X}')
			for _ in range(LENS[op]):
				value = (value << 8) | get()

		return Event(start, bytes(b[start:p]), kind, value, duration)

	def timeline(self, track, loop_passes=2, until_tick=None):
		p = self.pointers[track]
		tick = bank = program = transpose = 0
		starts = [None] * 4
		counters = [0] * 4
		forever = {}
		notes = []
		events = []

		for _ in range(200000):
			if until_tick is not None and tick >= until_tick:
				break
			e = self.event(p)
			p += len(e.raw)
			op = e.raw[0]
			v = e.value
			events.append((tick, e))

			if op < 128:
				tick += v
			elif op < 192:
				notes.append(Note(
					track,
					e.offset,
					tick,
					v + transpose,
					e.duration,
					int((op & 63) / 63 * 127),
					bank,
					program,
				))
			elif op == 0xc2:
				bank = v * 2
			elif op == 0xc4:
				program = v
			elif op == 0xdd:
				transpose += v if v < 128 else v - 256
			elif 0xd0 <= op <= 0xd3:
				starts[op - 0xd0] = p
			elif 0xd4 <= op <= 0xd7:
				i = op - 0xd4
				if starts[i] is None:
					raise ValueError('Oops. Loop without start')

				if v == 0:
					forever[e.offset] = forever.get(e.offset, 0) + 1
					if until_tick is None and forever[e.offset] >= loop_passes:
						break

					p = starts[i]
				else:
					counters[i] -= 1
					if counters[i] != 0:
						if counters[i] < 0:
							counters[i] = v
						p = starts[i]
			elif 0xd8 <= op <= 0xdb:
				i = op - 0xd8
				if counters[i] == 1:
					counters[i] = 0
					p += v
			elif op == 0xce:
				forever[e.offset] = forever.get(e.offset, 0) + 1
				if until_tick is None and forever[e.offset] >= loop_passes:
					break

				p += v if v < 32768 else v - 65536
			elif op == 0xff:
				break
		else:
			raise ValueError('Oops. Event budget exceeded')

		return notes, events

	def full_trace(self, track, horizon=None):
		# complete native passes through horizon. it is bounded by timeline event budget.
		passes = 2
		while True:
			notes, trace = self.timeline(track, loop_passes=passes)
			if horizon is None or trace[-1][0] >= horizon or trace[-1][1].raw[0] == 0xff:
				return notes, trace
			if passes >= 4096:
				raise ValueError('Oops. Preview exceeds supported loop expansion')

			passes *= 2

	def edit_note(self, offset, pitch=None, velocity=None, duration=None):
		e = self.event(offset)
		if e.kind != 'Note':
			raise ValueError('Oops. Not a note')
		if pitch is not None and not 0 <= pitch <= 127:
			raise ValueError('Oops. Pitch must be 0-127')
		if velocity is not None and not 0 <= velocity <= 63:
			raise ValueError('Oops. Native velocity must be 0-63')
		if duration is not None and not 0 <= duration < 128 ** (len(e.raw) - 2):
			raise ValueError('Oops. Duration would change encoded width')

		if pitch is not None:
			self.data[offset + 1] = (e.raw[1] & 128) | pitch
		if velocity is not None:
			self.data[offset] = 128 | velocity
		if duration is not None:
			width = len(e.raw) - 2
			for i in range(width):
				self.data[offset + 2 + i] = ((duration >> (7 * (width - i - 1))) & 127) | (128 if i < width - 1 else 0)

	def edit_program(self, offset, program):
		if self.event(offset).raw[0] != 0xc4 or not 0 <= program <= 127:
			raise ValueError('Oops. Invalid program edit')
		self.data[offset + 1] = program

	def program_target(self, track, tick):
		# put the change before the note if there is one here
		_, trace = self.full_trace(track, tick + 1)
		target = next(((t, e) for t, e in trace if t == tick and e.kind == 'Note'), None)
		if target is None:
			target = next(((t, e) for t, e in reversed(trace) if e.kind == 'Rest' and t <= tick < t + e.value), None)
		if target is None:
			raise ValueError('Choose a playhead position inside the track.')

		bank = program = 0
		existing = None

		for t, e in trace:
			if (t, e) == target:
				break
			if e.kind == 'Bank':
				bank = e.value
				existing = None
			elif e.kind == 'Instrument':
				program = e.value
				existing = e.offset if t == tick else None

		return target, bank, program, existing

	def add_program(self, track, tick, program):
		from instruments import CATALOG
		_, bank, _, existing = self.program_target(track, tick)
		if program not in CATALOG.get(bank, ()):
			raise ValueError('Choose a valid instrument for this bank.')

		if existing is not None:
			self.edit_program(existing, program)
			return existing
		return self.edit_ctrl(track, tick, None, program, 0xc4)

	def edit_bend(self, track, tick, offset, value):
		return self.edit_ctrl(track, tick, offset, value, 0xc3)

	def edit_ctrl(self, track, tick, offset, value, opcode, scoped=False):
		if opcode not in CTRL_LIMITS:
			raise ValueError('Oops. Unsupported editable controller')
		lo, hi = CTRL_LIMITS[opcode]
		if value is not None and (not isinstance(value, int) or not lo <= value <= hi):
			raise ValueError(f'Oops. Native controller value must be {lo}..{hi}')

		width = LENS[opcode]
		encoded = None if value is None else (value & ((1 << (8 * width)) - 1))
		_, trace = self.timeline(track, loop_passes=5)

		if offset is not None:
			e = self.event(offset)
			if e.raw[0] != opcode or not any(x.offset == offset for _, x in trace):
				raise ValueError('Oops. Not the selected controller in this track')

			if value is not None:
				if any(t != track and any(x.offset == offset for _, x in self.timeline(t)[1]) for t in self.pointers):
					raise ValueError('Oops. Controller is shared with another track')
				self.data[offset + 1:offset + 1 + width] = encoded.to_bytes(width, "big")
				return offset

			replacement = b''
			before = 0
		else:
			if value is None:
				return
			command = bytes((opcode,)) + encoded.to_bytes(width, "big")

			# split the rest at this tick, keeping its total length
			_, visible = self.full_trace(track, tick + 1)
			hits = [(t, x) for t, x in visible if x.kind == 'Rest' and t <= tick < t + x.value]

			# at note-on, insert ctrl before the note
			onsets = [(t, x) for t, x in visible if t == tick and x.kind == 'Note']
			if (scoped or opcode == 0xc4) and onsets and not any(t < tick for t, _ in hits):
				hits = []
			if hits:
				t, e = hits[-1]
				before = tick - t

				def rest(n):
					if not n:
						return b''
					return bytes((n >> (7 * j)) & 127 for j in reversed(range((n.bit_length() + 6) // 7)))

				replacement = rest(before) + command + rest(e.value - before)
			else:
				hits = onsets
				if scoped and not hits:
					# a note can end exactly at a finite or infinite track terminator
					hits = [(t, x) for t, x in visible if t == tick and (x.raw[0] == 0xff or 0xd4 <= x.raw[0] <= 0xd7)]
				if not hits:
					raise ValueError('Oops. Choose a tick inside a native rest or at a note onset')

				t, e = hits[0]
				before = 0
				replacement = command + e.raw

			offset = e.offset

		start = self.pointers[track]
		end = min((p for p in self.pointers.values() if p > start), default=len(self.data))
		if not start <= offset < end:
			raise ValueError('Oops. Controller outside track block')
		if any(t != track and any(start <= x.offset < end for _, x in self.timeline(t)[1]) for t in self.pointers):
			raise ValueError('Oops. Shared track data unsupported for controller insertion/removal')

		physical = {x.offset: x for _, x in trace}
		if any(not start <= o < end or x.raw[0] in (0xcc, 0xce) for o, x in physical.items()):
			raise ValueError('Oops. Unsupported jumps for controller insertion/removal')

		patch_start = offset
		patch_end = offset + len(e.raw)

		if value is None:
			previous = next((x for x in physical.values() if x.offset + len(x.raw) == offset and x.kind == 'Rest'), None)
			following = physical.get(patch_end)
			if previous is not None and following is not None and following.kind == 'Rest':
				patch_start = previous.offset
				patch_end = following.offset + len(following.raw)
				total = previous.value + following.value
				replacement = bytes((total >> (7 * j)) & 127 for j in reversed(range(max(1, (total.bit_length() + 6) // 7))))

		delta = len(replacement) - (patch_end - patch_start)

		def mapped(o):
			if patch_start < o < patch_end:
				raise ValueError('Oops. Jump or track pointer inside edited controller range')
			return o + delta if o >= patch_end else o

		data = bytearray(self.data)
		data[patch_start:patch_end] = replacement

		for o, x in physical.items():
			if 0xd8 <= x.raw[0] <= 0xdb:
				target = o + len(x.raw) + x.value
				if not start <= target <= end:
					raise ValueError('Oops. Loop break outside track')

				distance = mapped(target) - mapped(o) - len(x.raw)
				if not 0 <= distance <= 65535:
					raise ValueError('Oops. Loop break out of range')

				struct.pack_into('>H', data, mapped(o) + 1, distance)

		for t, p in self.pointers.items():
			if not 33 <= mapped(p) <= 65535:
				raise ValueError('Oops. Track pointer out of range')
			struct.pack_into('>H', data, 1 + 2 * (t - 1), mapped(p))

		if len(data) > 65535:
			raise ValueError('Oops. Controller change exceeds the native pointer range')
		candidate = Sequence(data)

		def sig(n):
			return (n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program)

		for tr in self.pointers:
			old, oe = self.timeline(tr, loop_passes=5)
			new, ne = candidate.timeline(tr, loop_passes=5)
			expected_notes = list(map(sig, old))
			actual_notes = list(map(sig, new))

			if tr == track and opcode in (0xc2, 0xc4, 0xdd):
				# these commands can change note properties but not the notes themselves
				if [(t, e.raw) for t, e in oe if e.kind == 'Note'] != [(t, e.raw) for t, e in ne if e.kind == 'Note']:
					raise ValueError('Oops. Controller edit changed native notes')
				drop = {0xc2: 4, 0xc4: 5, 0xdd: 1}[opcode]
				expected_notes = [n[:drop] + n[drop+1:] for n in expected_notes]
				actual_notes = [n[:drop] + n[drop+1:] for n in actual_notes]

			if expected_notes != actual_notes:
				raise ValueError('Oops. Controller edit changed note timing. Value not applied')

			def controls(events):
				return [(t, x.raw) for t, x in events if x.raw[0] >= 192 and x.raw[0] != opcode and not 0xd0 <= x.raw[0] <= 0xdb]

			if controls(oe) != controls(ne) or oe[-1][0] != ne[-1][0]:
				raise ValueError('Oops. Controller edit changed control timing. Value not applied')
			expected = []

			for t, x in oe:
				if tr == track and x.offset == offset:
					if value is not None:
						expected.append((t + before, encoded))
					if x.raw[0] == opcode:
						continue

				if x.raw[0] == opcode:
					expected.append((t, x.value))

			if expected != [(t, x.value) for t, x in ne if x.raw[0] == opcode]:
				raise ValueError('Oops. Controller timing validation failed; not applied')

		self.data = candidate.data
		self.pointers = candidate.pointers
		if value is not None:
			return patch_start + (len(rest(before)) if e.kind == 'Rest' and before else 0)

	def edit_ctrl_span(self, track, tick, offset, value, opcode):
		# verify the full edit before replacing the seq
		if opcode not in (0xc3, 0xc5, 0xe1):
			raise ValueError('Oops. Unsupported editable controller')
		lo = -128 if opcode == 0xc3 else 0
		if value is not None and (not isinstance(value, int) or not lo <= value <= 127):
			raise ValueError(f'Oops. Native controller value must be {lo}..127')

		candidate = Sequence(self.bytes())
		if value is None:
			candidate.edit_ctrl(track, tick, offset, value, opcode)
		else:
			from transport import loop_bounds
			bounds = loop_bounds(self.timeline(track)[1])
			period = bounds[1] - bounds[0] if bounds else 0
			phase = bounds[0] + (tick - bounds[0]) % period if bounds and tick >= bounds[0] else tick
			notes, trace = self.timeline(track, loop_passes=5)
			terminal = trace[-1][0]
			if phase >= terminal:
				raise ValueError('Oops. Choose a point inside the track')

			starts = {phase}
			if bounds and phase >= bounds[0]:
				starts.update(range(phase, terminal, period))

			def points(events):
				return [(t, e.offset, e.value) for t, e in events if e.raw[0] == opcode]

			old = points(trace)
			segments = ctrl_segments(notes, old, starts, terminal)
			old_ticks = [p[0] for p in old]

			def at(pts, ticks, t):
				i = bisect_right(ticks, t)
				return pts[i - 1][2] if i else 0

			def verify(candidate):
				ns, events = candidate.timeline(track, loop_passes=5)
				if loop_bounds(events) != bounds or events[-1][0] != terminal:
					raise ValueError('Oops. Controller edit changed native loop timing')

				def sig(n):
					return (n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program)

				if list(map(sig, ns)) != list(map(sig, notes)):
					raise ValueError('Oops. Controller edit changed unrelated notes')

				def controls(events):
					return [(t, e.raw) for t, e in events if e.raw[0] >= 192 and e.raw[0] != opcode and not 0xd0 <= e.raw[0] <= 0xdb]

				if controls(trace) != controls(events):
					raise ValueError('Oops. Controller edit changed unrelated commands')
				new = points(events)
				new_ticks = [p[0] for p in new]
				checks = sorted({0, terminal - 1} | set(old_ticks) | set(new_ticks) | {t for a, b, _ in segments for t in (a, b)})
				seg_starts = [a for a, _, _ in segments]

				def inside(t):
					i = bisect_right(seg_starts, t) - 1
					return i >= 0 and t < segments[i][1]

				for t in checks:
					if 0 <= t < terminal:
						expected = value & 255 if inside(t) else at(old, old_ticks, t)
						if at(new, new_ticks, t) != expected:
							raise ValueError('Oops. Controller edit would affect notes outside the selected segment')

				# check the controller at note-on as well as the time-domain curve
				def onsets(events):
					state = 0
					for t, e in events:
						if e.raw[0] == opcode:
							state = e.value
						elif e.kind == 'Note':
							yield t, state

				for (t, before), (_, after) in zip(onsets(trace), onsets(events)):
					if not inside(t) and before != after:
						raise ValueError('Oops. Controller edit changed the state at an unrelated note onset')

			try:
				# patch in place if only this occurrence and its infinite repeats change
				old_offset = next((o for t, o, _ in reversed(old) if t == phase), None)
				changed = candidate.edit_ctrl(track, phase, old_offset, value, opcode, scoped=True)
				new = points(candidate.timeline(track, loop_passes=5)[1])
				if {t for t, o, _ in new if o == changed and t < terminal} != starts:
					raise ValueError('Oops. Finite pattern occurrence must be isolated')

				for a, b, restore in segments:
					new_ticks = [p[0] for p in new]
					if b >= terminal or b in starts or at(new, new_ticks, b) == restore:
						continue
					if b in new_ticks:
						raise ValueError('Oops. Linked restoration conflicts with the next command')

					encoded = restore - 256 if opcode == 0xc3 and restore >= 128 else restore
					candidate.edit_ctrl(track, b, None, encoded, opcode, scoped=True)
					new = points(candidate.timeline(track, loop_passes=5)[1])

				verify(candidate)
			except (ValueError, IndexError, struct.error):
				# expand/repack finite patterns in this track only.
				candidate = self.isolate_ctrl(
					track,
					phase,
					segments[0][1],
					value & 255,
					opcode,
					bounds,
				)
				verify(candidate)

		# a shared native block must not silently change another track
		for other in self.pointers:
			if other == track:
				continue
			old_events = self.timeline(other, loop_passes=5)[1]
			new_events = candidate.timeline(other, loop_passes=5)[1]
			if [(t, e.raw) for t, e in old_events] != [(t, e.raw) for t, e in new_events]:
				raise ValueError('Oops. Controller edit would change another track')

		self.data = candidate.data
		self.pointers = candidate.pointers

	def isolate_ctrl(self, track, tick, stop, value, opcode, bounds):
		from structure import rest
		_, trace = self.timeline(track, loop_passes=1)
		start = self.pointers[track]
		end = min((p for p in self.pointers.values() if p > start), default=len(self.data))
		if any(not start <= e.offset < end or e.raw[0] in (0xcc, 0xce) for _, e in trace):
			raise ValueError('Oops. Cannot isolate a controller in a track with unsupported jumps')
		if any(t != track and any(start <= e.offset < end for _, e in self.timeline(t)[1]) for t in self.pointers):
			raise ValueError('Oops. Cannot isolate a shared track block')

		terminal = trace[-1][0]
		if bounds and tick < bounds[0] < stop:
			raise ValueError('Oops. Controller interval crosses the native loop start')
		if stop > terminal:
			raise ValueError('Oops. Controller interval crosses the native loop end')

		def records(events):
			return [(t, e.raw) for t, e in events if e.raw[0] >= 128 and not 0xd0 <= e.raw[0] <= 0xdb and e.raw[0] != 0xff]

		if bounds:
			if not 0xd4 <= trace[-1][1].raw[0] <= 0xd7 or trace[-1][1].value:
				raise ValueError('Oops. Unsupported infinite loop for controller isolation')
			slot = trace[-1][1].raw[0] - 0xd4
			entry = max(i for i, (t, e) in enumerate(trace) if t == bounds[0] and e.raw[0] == 0xd0 + slot)
			sections = [
				(records(trace[:entry]), 0, bounds[0], 0),
				(records(trace[entry + 1:]), bounds[0], terminal, 1 << slot),
			]
			chosen = 0 if tick < bounds[0] else 1
		else:
			slot = None
			sections = [(records(trace), 0, terminal, 0)]
			chosen = 0

		# leave ctrl state outside the selection alone
		items, a, b, mask = sections[chosen]
		prior = 0
		for t, e in trace:
			if t >= stop:
				break
			if e.raw[0] == opcode:
				prior = e.value

		def insert_at(items, t, raw):
			# place new controls before the first note at the same tick
			index = next((i for i, (time, data) in enumerate(items) if time > t or time == t and 128 <= data[0] < 192), len(items))
			items.insert(index, (t, raw))

		# replace the last explicit controller at this tick, otherwise add one
		index = next((i for i in range(len(items) - 1, -1, -1) if items[i][0] == tick and items[i][1][0] == opcode), None)
		if index is not None:
			items[index] = (tick, bytes((opcode, value)))
		else:
			insert_at(items, tick, bytes((opcode, value)))

		if prior != value:
			# restore before existing events. a same-tick ctrl may follow note-on
			index = next((i for i, (t, _) in enumerate(items) if t >= stop), len(items))
			items.insert(index, (stop, bytes((opcode, prior))))

		def encode(items, a, b, mask):
			tokens = []
			now = a

			for t, raw in items:
				if not a <= t <= b:
					raise ValueError('Oops. Controller lies outside its native loop section')
				if t > now:
					tokens.append(rest(t - now))
				tokens.append(raw)
				now = t

			if b > now:
				tokens.append(rest(b - now))
			return compress_runs(tokens, [mask] * len(tokens))

		out = encode(*sections[0])
		if bounds:
			out += bytes((0xd0 + slot,)) + encode(*sections[1]) + bytes((0xd4 + slot, 0))
		out += b'\xff'
		data = bytearray(self.data[:start]) + out + self.data[end:]
		delta = len(out) - (end - start)
		if len(data) > 65535:
			raise ValueError('Oops. Controller isolation exceeds the native pointer range')

		for t, p in self.pointers.items():
			struct.pack_into('>H', data, 1 + 2 * (t - 1), p + delta if p >= end else p)
		return Sequence(data)

	def bytes(self):
		return bytes(self.data)

	def edit_copy(self, track, index, pitch=None, velocity=None, duration=None):
		self.edit_copies(track, {index: dict(pitch=pitch, velocity=velocity, duration=duration)})

	def edit_copies(self, track, edits, until_tick=None):
		# atomic occurrence edits. we expand loops once, preserving original infinite tail.
		notes, trace = self.timeline(track, until_tick=until_tick)
		visible = notes

		# finish the last edited pass, even beyond the UI cutoff
		full, trace = self.full_trace(track, until_tick)
		if len(full) < len(notes):
			raise ValueError('Oops. Preview exceeds supported loop expansion')

		notes = full
		if not edits:
			return

		start = self.pointers[track]
		end = min((p for p in self.pointers.values() if p > start), default=len(self.data))
		if any(t != track and p == start for t, p in self.pointers.items()):
			raise ValueError('Oops. Shared track pointers unsupported')

		replacements = {}
		wanted = {}

		for i, change in edits.items():
			n = notes[i]
			e = self.event(n.offset)
			pitch = change.get('pitch')
			vel = change.get('velocity')
			dur = change.get('duration')
			pitch = e.value if pitch is None else pitch
			vel = e.raw[0] & 63 if vel is None else vel

			dur = e.duration if dur is None else dur
			if not 0 <= pitch <= 127 or not 0 <= vel <= 63 or not 0 <= dur < 128 ** 5 or not 0 <= n.pitch + pitch - e.value <= 127:
				raise ValueError('Oops. Note value out of range')

			width = max(len(e.raw) - 2, max(1, (dur.bit_length() + 6) // 7))
			raw = bytes([128 | vel, (e.raw[1] & 128) | pitch] + [((dur >> (7 * j)) & 127) | (128 if j else 0) for j in reversed(range(width))])

			if raw != e.raw:
				replacements[i] = raw
				wanted[i] = (
					n.tick,
					n.pitch + pitch - e.value,
					dur,
					int(vel / 63 * 127),
					n.bank,
					n.program,
				)

		if not replacements:
			return
		for t in self.pointers:
			if t != track and any(start <= e.offset < end for _, e in self.timeline(t)[1]):
				raise ValueError('Oops. Shared track data unsupported')

		# transpose the infinite tail too, even past the preview cutoff
		if visible and set(edits) == set(range(len(visible))) and all(
				c.get('pitch') is not None and c.get('velocity') is None and c.get('duration') is None for c in edits.values()):
			shifts = {edits[i]['pitch'] - self.event(n.offset).value for i, n in enumerate(visible)}
			if len(shifts) == 1:
				shift = shifts.pop()
				future = self.timeline(track)[0] + notes
				offsets = {n.offset for n in future}
				if any(not 0 <= n.pitch + shift <= 127 or not 0 <= self.event(n.offset).value + shift <= 127 for n in future):
					raise ValueError('Oops. Selection exceeds pitch range in a later point')

				data = bytearray(self.data)
				for o in offsets:
					data[o + 1] = (data[o + 1] & 128) | ((data[o + 1] & 127) + shift)
				self.data = data
				return

		# patch shared bytes if all copies agree, and later loops inherit the edit
		groups = defaultdict(list)
		for i, n in enumerate(visible):
			groups[n.offset].append(i)
		full_counts = defaultdict(int)

		for n in notes:
			full_counts[n.offset] += 1
		patch = {}
		for i, raw in replacements.items():
			o = notes[i].offset
			if o in groups and (len(groups[o]) > 1 or full_counts[o] == 1) and all(replacements.get(j, self.event(o).raw) == raw for j in groups[o]):
				patch[o] = raw

		if patch:
			try:
				candidate = self.patch_shared(track, patch, trace, start, end)
				# keep compatible shared edits. split the rest, then verify after
				remaining = {i: edits[i] for i in replacements if notes[i].offset not in patch}
				if remaining:
					candidate.edit_copies(track, remaining, until_tick=until_tick)

				def sig(n):
					return (n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program)

				actual = list(map(sig, candidate.timeline(track, until_tick=until_tick)[0]))
				if actual == [wanted.get(i, sig(n)) for i, n in enumerate(visible)]:
					self.data = candidate.data
					self.pointers = candidate.pointers
					return
			except (ValueError, IndexError, struct.error):
				pass

		# split/repack loops if a direct patch cannot satisfy all edits
		if any(e.raw[0] in (0xcc, 0xce) for _, e in trace):
			raise ValueError('Oops. Independent edits of tracks with jumps unsupported')
		if any(not start <= e.offset < end for _, e in trace):
			raise ValueError('Oops. Track control flow leaves its block')

		positions = [i for i, (_, e) in enumerate(trace) if e.kind == 'Note']
		chosen = {positions[i]: raw for i, raw in replacements.items()}
		boundaries = [i for i, (_, e) in enumerate(trace) if 0xd4 <= e.raw[0] <= 0xd7 and e.value == 0]
		tail = b''
		prefix = trace

		if boundaries:
			boundary = next(i for i in boundaries if i >= max(chosen))
			loop_end = trace[boundary][1]
			if any(trace[i][1].offset != loop_end.offset for i in boundaries):
				raise ValueError('Oops. Multiple infinite loops unsupported')

			starts = [e.offset for _, e in trace[:boundary] if e.raw[0] == loop_end.raw[0] - 4]
			if not starts:
				raise ValueError('Oops. Missing infinite loop start')

			tail = bytes(self.data[starts[-1]:end])
			prefix = trace[:boundary + 1]

		horizon = trace[-1][0]
		old = self.timeline(track, until_tick=horizon + 1)[0]

		def sig(n):
			return (n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program)

		def controls(seq):
			return [(tick, e.raw) for tick, e in seq.timeline(track, until_tick=horizon)[1] if tick < horizon and e.raw[0] >= 192 and not 0xd0 <= e.raw[0] <= 0xdb]

		want_ctrls = controls(self)
		# keep untouched finite loops raw and fall back to verified recompression
		options = {self.pack_trace(prefix, chosen, reuse=False) + tail}
		try:
			options.add(self.pack_trace(prefix, chosen, reuse=True) + tail)
		except (ValueError, IndexError, struct.error):
			pass

		error = None
		for out in sorted(options, key=len):
			try:
				delta = len(out) - (end - start)
				data = bytearray(self.data[:start]) + out + self.data[end:]
				for t, p in self.pointers.items():
					new = p + delta if p >= end else p
					if new > 65535:
						raise ValueError('Oops. Expanded track exceeds 16-bit pointer range')

					struct.pack_into('>H', data, 1 + 2 * (t - 1), new)

				candidate = Sequence(data)
				new = candidate.timeline(track, until_tick=horizon + 1)[0]
				if len(new) < len(notes) or len(old) != len(new):
					raise ValueError('Oops. Expanded track lost or added notes')
				if [wanted.get(i, sig(n)) for i, n in enumerate(old)] != list(map(sig, new)):
					raise ValueError('Oops. Edit failed note/timing validation')
				if want_ctrls != controls(candidate):
					raise ValueError('Oops. Edit changed effect timing')

				self.data = candidate.data
				self.pointers = candidate.pointers
				return
			except (ValueError, IndexError, struct.error) as exc:
				error = exc

		raise ValueError('Oops. No verified encoding for this edit: ' + str(error))

	def patch_shared(self, track, patch, trace, start, end):
	
		"""
        Replace shared commands once, adjusting local loop-break distances.
        Width changes are supported for self-contained known control flow.
        """
		
		deltas = {o: len(raw) - len(self.event(o).raw) for o, raw in patch.items()}
		resized = any(deltas.values())
		physical = {e.offset: e for _, e in trace}
		if any(not start <= o < end for o in patch):
			raise ValueError('Oops. Note outside track block')
		if resized and any(not start <= o < end or e.raw[0] in (0xcc, 0xce) for o, e in physical.items()):
			raise ValueError('Oops. Cannot relocate unknown track jumps')

		def mapped(o):
			return o + sum(d for a, d in deltas.items() if a < o)

		data = bytearray(self.data)
		for o, raw in sorted(patch.items(), reverse=True):
			data[o:o + len(self.event(o).raw)] = raw
		if resized:
			for o, e in physical.items():
				if 0xd8 <= e.raw[0] <= 0xdb:
					target = o + len(e.raw) + e.value
					if not start <= target <= end:
						raise ValueError('Oops. Loop break leaves track block')

					distance = mapped(target) - (mapped(o) + len(e.raw))
					if not 0 <= distance <= 65535:
						raise ValueError('Oops. Loop break distance exceeds native range')

					struct.pack_into('>H', data, mapped(o) + 1, distance)

			for t, p in self.pointers.items():
				new = mapped(p)
				if new > 65535:
					raise ValueError('Oops. Track pointer exceeds native range')

				struct.pack_into('>H', data, 1 + 2 * (t - 1), new)

		candidate = Sequence(data)
		# check later loop passes too
		old, old_events = self.timeline(track, loop_passes=5)
		new, new_events = candidate.timeline(track, loop_passes=5)
		if len(old) != len(new):
			raise ValueError('Oops. Shared edit changed note count')

		for n, m in zip(old, new):
			raw = patch.get(n.offset)
			if raw is None:
				expected = (n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program)
			else:
				dur = 0
				for byte in raw[2:]:
					dur = (dur << 7) | (byte & 127)
				pitch = n.pitch + (raw[1] & 127) - self.event(n.offset).value
				expected = (n.tick, pitch, dur, int((raw[0] & 63) / 63 * 127), n.bank, n.program)

			if expected != (
				m.tick,
				m.pitch,
				m.duration,
				m.velocity,
				m.bank,
				m.program,
			) or not 0 <= m.pitch <= 127:
				raise ValueError('Oops. Shared edit changed unrelated notes or pitch range')

		def controls(events):
			return [(tick, e.raw) for tick, e in events if e.raw[0] >= 192 and not 0xd0 <= e.raw[0] <= 0xdb]

		if controls(old_events) != controls(new_events):
			raise ValueError('Oops. Shared edit changed control timing')
		return candidate

	def reuse_blocks(self, trace, changed_ids, skip_ticks=()):
		# Find complete unchanged finite loop executions with self-contained flow.
		blocks = {}
		physical = {e.offset: e for _, e in trace}
		starts = {}

		for o, e in sorted(physical.items()):
			op = e.raw[0]
			if 0xd0 <= op <= 0xd3:
				starts[op - 0xd0] = o
			elif 0xd4 <= op <= 0xd7:
				a = starts.pop(op - 0xd4, None)
				b = o + len(e.raw)
				if a is None or not e.value:
					continue

				pos = a
				mask = 0
				valid = True

				while pos < b:
					x = self.event(pos)
					code = x.raw[0]
					pos += len(x.raw)
					if 0xd0 <= code <= 0xdb:
						mask |= 1 << ((code - 0xd0) % 4)
					if 0xd8 <= code <= 0xdb and not a <= x.offset + len(x.raw) + x.value <= b:
						valid = False
					if code in (0xcc, 0xce) or (0xd4 <= code <= 0xd7 and not x.value):
						valid = False

				if valid and pos == b:
					blocks[a] = (b, mask)

		changes = sorted(changed_ids)
		times = sorted(skip_ticks)
		result = {}
		i = 0

		while i < len(trace):
			tick, e = trace[i]
			op = e.raw[0]

			if e.offset in blocks and 0xd0 <= op <= 0xd3:
				b, mask = blocks[e.offset]
				j = i + 1
				while j < len(trace) and e.offset <= trace[j][1].offset < b:
					j += 1
				k = bisect_left(changes, i)
				q = bisect_left(times, tick)

				if (j < len(trace) and trace[j][1].offset == b and (k == len(changes) or changes[k] >= j)
						and (q == len(times) or times[q] > trace[j][0])):
					result[i] = (j, bytes(self.data[e.offset:b]), mask)
					i = j
					continue

			i += 1

		return result

	def pack_trace(self, trace, chosen, reuse=True):
		# retain unchanged finite loop blocks. expand divergent passes only.
		blocks = self.reuse_blocks(trace, chosen) if reuse else {}
		tokens = []
		masks = []
		pending = 0

		def flush():
			nonlocal pending
			if pending:
				parts = [pending & 127]
				pending >>= 7
				while pending:
					parts.append(pending & 127)
					pending >>= 7

				tokens.append(bytes(reversed(parts)))
				masks.append(0)

		i = 0
		while i < len(trace):
			_, e = trace[i]
			op = e.raw[0]

			if i in blocks:
				j, raw, mask = blocks[i]
				flush()
				tokens.append(raw)
				masks.append(mask)
				i = j
				continue

			i += 1
			if op < 128:
				pending += e.value
				continue
			if 0xd0 <= op <= 0xdb:
				continue

			raw = chosen.get(i - 1, e.raw)
			if raw:
				flush()
				tokens.append(raw)
				masks.append(0)

		flush()
		return compress_runs(tokens, masks)

	def pack_splice(self, trace, records, removed_ids, insert_ticks, terminal):
		# re-use unchanged native finite loops during structural timing edits.
		blocks = self.reuse_blocks(trace, removed_ids, insert_ticks)
		if not blocks:
			return None

		ranges = sorted((i, j) for i, (j, raw, mask) in blocks.items())
		starts = [i for i, j in ranges]
		from bisect import bisect_right
		packed = []

		for t, order, raw in records:
			k = bisect_right(starts, order) - 1
			if k >= 0 and order < ranges[k][1]:
				continue

			packed.append((t, order, raw, 0, t))

		for i, (j, raw, mask) in blocks.items():
			packed.append((trace[i][0], i, raw, mask, trace[j][0]))
		packed.sort(key=lambda x: x[:2])
		tokens = []
		masks = []
		now = 0

		def rest(delta):
			if delta < 0:
				raise ValueError('Oops. Reused loop overlaps changed event')
			if delta:
				parts = [delta & 127]
				delta >>= 7
				while delta:
					parts.append(delta & 127)
					delta >>= 7

				tokens.append(bytes(reversed(parts)))
				masks.append(0)

		for t, order, raw, mask, finish in packed:
			rest(t - now)
			tokens.append(raw)
			masks.append(mask)
			now = finish

		rest(terminal - now)
		return compress_runs(tokens, masks)

	def splice_notes(self, track, remove=(), additions=(), horizon=None, automation=()):
	
		"""
        Replace individual occurrences, preserving absolute control times and original loop tail.
        -tick
        -sounding pitch
        -duration
        -native velocity (0..63).
        
        Validate candidate before publishing. Returns visible selected indices.
        """
		
		remove = set(remove)
		additions = list(additions)
		automation = list(automation)
		if not remove and not additions:
			return set()

		notes, trace = self.full_trace(track, horizon)
		if horizon is None:
			horizon = trace[-1][0]
		if any(i < 0 or i >= len(notes) or notes[i].tick >= horizon for i in remove):
			raise ValueError('Oops. Note outside editable preview')

		start = self.pointers[track]
		end = min((p for p in self.pointers.values() if p > start), default=len(self.data))
		if any(t != track and any(start <= e.offset < end for _, e in self.timeline(t)[1]) for t in self.pointers):
			raise ValueError('Oops. Shared track data unsupported')
		if any(e.raw[0] in (0xcc, 0xce) or not start <= e.offset < end for _, e in trace):
			raise ValueError('Oops. Unsupported track jumps')

		bounds = [i for i, (t, e) in enumerate(trace) if 0xd4 <= e.raw[0] <= 0xd7 and e.value == 0]
		tail = b''

		if bounds:
			boundary = next((i for i in bounds if trace[i][0] >= horizon), None)
			if boundary is None:
				raise ValueError('Oops. Edit outside loop preview')

			loop = trace[boundary][1]
			starts = [e.offset for _, e in trace[:boundary] if e.raw[0] == loop.raw[0] - 4]
			if not starts or any(trace[i][1].offset != loop.offset for i in bounds):
				raise ValueError('Oops. Unsupported loop structure')

			tail = bytes(self.data[starts[-1]:end])
			# reuse the tail after the editable prefix instead of duplicating it
			entry = next((i for i, (t, e) in enumerate(trace[:boundary]) if e.offset == starts[-1] and t >= horizon), None)

			if entry is not None:
				terminal = trace[entry][0]
				trace = trace[:entry]
			else:
				terminal = trace[boundary][0]
				trace = trace[:boundary + 1]
		else:
			terminal = trace[-1][0]

		def sig(n):
			return (n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program)

		retained = [n for i, n in enumerate(notes) if i not in remove and n.tick < terminal]
		spans = sorted([(n.tick, n.tick + max(1, n.duration), False) for n in retained] + [(t, t + max(1, d), True) for t, p, d, v in additions])
		for t, p, d, v in additions:
			if not (0 <= t < horizon and t + d <= horizon and 0 <= p <= 127 and 0 <= d <= 65535 and 0 <= v <= 63):
				raise ValueError('Oops. Note outside editable time or pitch range')

		for i, (a, b, new) in enumerate(spans):
			for c, d, other in spans[i + 1:]:
				if c >= b:
					break
				if new or other:
					raise ValueError('Oops. Notes cannot overlap within a track')

		records = []
		idx = 0
		removed_ids = set()

		for order, (tick, e) in enumerate(trace):
			op = e.raw[0]
			if e.kind == 'Note':
				if idx not in remove:
					records.append((tick, order, e.raw, None))
				else:
					removed_ids.add(order)

				idx += 1
			elif op >= 192 and not 0xd0 <= op <= 0xdb and op != 0xff:
				records.append((tick, order, e.raw, None))

		# lay the copied curves over the pasted notes only
		if automation:
			if len(automation) != len(additions):
				raise ValueError('Oops. Clipboard automation does not match notes')
			splices = sorted((t, t + max(1, d), changes) for (t, p, d, v), changes in zip(additions, automation))
			for a, b, changes in splices:
				if b > terminal or any(not 0 <= dt < b - a or len(raw) != 2 or raw[0] not in COPY_CONTROLS for dt, raw in changes):
					raise ValueError('Oops. Copied controller outside editable note')
				if any(n.tick < b and n.tick + max(1, n.duration) > a for n in retained):
					raise ValueError('Oops. Copied effects overlap another note')

			# use original values to restore the destination after each note
			points = {op: [] for op in COPY_CONTROLS}
			for tick, event in trace:
				if event.raw[0] in points:
					points[event.raw[0]].append((tick, event.raw))
			point_ticks = {op: [t for t, _ in items] for op, items in points.items()}
			starts = [a for a, _, _ in splices]
			filtered = []
			for tick, order, raw, new in records:
				i = bisect_right(starts, tick) - 1
				if i >= 0 and tick < splices[i][1] and raw[0] in COPY_CONTROLS:
					removed_ids.add(order)
				else:
					filtered.append((tick, order, raw, new))
			records = filtered
			state = {}
			previous_end = None
			for k, (a, b, changes) in enumerate(splices):
				if previous_end != a:
					for op in COPY_CONTROLS:
						i = bisect_left(point_ticks[op], a)
						state[op] = points[op][i - 1][1] if i else bytes((op, CTRL_DEFAULTS.get(op, 0)))
				for dt, raw in changes:
					if dt or state[raw[0]] != raw:
						records.append((a + dt, len(trace), raw, None))
					state[raw[0]] = raw
				previous_end = b
				if k + 1 < len(splices) and splices[k + 1][0] == b:
					continue
				for op in COPY_CONTROLS:
					i = bisect_left(point_ticks[op], b)
					restore = points[op][i - 1][1] if i else bytes((op, CTRL_DEFAULTS.get(op, 0)))
					if state[op] != restore and (b < terminal or tail):
						# before any existing command at the next onset
						records.append((b, -1, restore, None))

		for i, (t, p, d, v) in enumerate(additions):
			records.append((t, len(trace) + 1 + i, b'', (p, d, v)))
		records.sort(key=lambda x: x[:2])
		out = []
		now = 0
		bank = program = transpose = 0
		expected = []

		selected = set()
		packed_records = []

		def rest(delta):
			if delta:
				parts = [delta & 127]
				delta >>= 7
				while delta:
					parts.append(delta & 127)
					delta >>= 7

				out.append(bytes(reversed(parts)))

		for t, order, raw, new in records:
			rest(t - now)
			now = t

			if new is not None:
				p, d, v = new
				native = p - transpose
				if not 0 <= native <= 127:
					raise ValueError('Oops. Pitch outside native range at destination')

				width = max(1, (d.bit_length() + 6) // 7)
				raw = bytes([128 | v, native] + [((d >> (7 * j)) & 127) | (128 if j else 0) for j in reversed(range(width))])
				selected.add(len(expected))
				expected.append((t, p, d, int(v / 63 * 127), bank, program))
			elif raw[0] < 192:
				duration = 0
				for b in raw[2:]:
					duration = (duration << 7) | (b & 127)
				expected.append((
					t,
					(raw[1] & 127) + transpose,
					duration,
					int((raw[0] & 63) / 63 * 127),
					bank,
					program,
				))
			elif raw[0] == 0xc2:
				bank = raw[1] * 2
			elif raw[0] == 0xc4:
				program = raw[1]
			elif raw[0] == 0xdd:
				transpose += raw[1] if raw[1] < 128 else raw[1] - 256

			out.append(raw)
			packed_records.append((t, order, raw))

		rest(terminal - now)
		suffix = tail or b'\xff'
		options = {compress_runs(out) + suffix}

		try:
			reused = None if automation else self.pack_splice(
				trace,
				packed_records,
				removed_ids,
				[t for t, p, d, v in additions],
				terminal,
			)

			if reused is not None and not automation:
				options.add(reused + suffix)
		except (ValueError, IndexError, struct.error):
			pass

		# check notes, effects and the next loop before commit
		limit = terminal
		if tail:
			ticks = [t for t, e in self.timeline(track)[1] if e.offset == loop.offset and e.raw == loop.raw]
			limit = terminal + (ticks[1] - ticks[0] if len(ticks) > 1 else 0)
		old_all, old_trace = self.timeline(track, until_tick=limit)
		old_suffix = [sig(n) for n in old_all if terminal <= n.tick < limit]

		def controls(trace):
			return [(t, e.raw) for t, e in trace if t < limit and e.raw[0] >= 192 and not 0xd0 <= e.raw[0] <= 0xdb and e.raw[0] != 0xff]

		expected_controls = controls(old_trace)
		if automation:
			# verify the exact new prefix and keep the old loop tail
			expected_controls = [(t, raw) for t, _, raw in packed_records
				if t < limit and raw[0] >= 192 and not 0xd0 <= raw[0] <= 0xdb and raw[0] != 0xff]
			if tail:
				expected_controls += [(t, raw) for t, raw in controls(old_trace) if t >= terminal]
		error = None
		for out in sorted(options, key=len):
			try:
				delta = len(out) - (end - start)
				data = bytearray(self.data[:start]) + out + self.data[end:]
				for t, p in self.pointers.items():
					new = p + delta if p >= end else p
					if new > 65535:
						raise ValueError('Oops. Expanded track exceeds 16-bit pointer range')

					struct.pack_into('>H', data, 1 + 2 * (t - 1), new)

				candidate = Sequence(data)
				new_all, new_trace = candidate.timeline(track, until_tick=limit)
				if [sig(n) for n in new_all if n.tick < limit] != expected + old_suffix:
					raise ValueError('Oops. Note splice changed unrelated notes or loop state')
				if expected_controls != controls(new_trace):
					raise ValueError('Oops. Note splice changed control timing')

				self.data = candidate.data
				self.pointers = candidate.pointers
				return selected
			except (ValueError, IndexError, struct.error) as exc:
				error = exc

		raise ValueError('Oops. No verified encoding for this splice: ' + str(error))

	def scale_volume(self, track, percent):
		if not 0 <= percent <= 200:
			raise ValueError('Oops. Volume scale must be 0-200%')
		offsets = {e.offset for _, e in self.timeline(track)[1] if e.raw[0] == 0xc6}
		if not offsets:
			raise ValueError('Oops. This track has no native master-volume commands')

		for t in self.pointers:
			if t != track and any(e.offset in offsets for _, e in self.timeline(t)[1]):
				raise ValueError('Oops. Shared track volume commands unsupported')
		for o in offsets:
			self.data[o + 1] = min(127, round(self.data[o + 1] * percent / 100))

	# Unique master-volume commands, including later native loop passes.
	# Set the maximum native master volume, retaining relative automation.
	def vol_profile(self, track):
		return {e.offset: e.value for _, e in self.timeline(track)[1] if e.raw[0] == 0xc6}

	def set_peak_vol(self, track, value, reference=None):
		if not 0 <= value <= 127:
			raise ValueError('Oops. Master volume must be 0-127')
		profile = self.vol_profile(track)
		if not profile:
			raise ValueError('Oops. This track has no native master-volume commands')

		for t in self.pointers:
			if t != track and any(e.offset in profile for _, e in self.timeline(t)[1]):
				raise ValueError('Oops. Shared track volume commands unsupported')
		if reference and profile.keys() == reference.keys() and max(reference.values()) > 0:
			profile = reference

		peak = max(profile.values())
		for o, v in profile.items():
			self.data[o + 1] = round(v * value / peak) if peak else value
