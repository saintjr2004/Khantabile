# Khantabile by jay_ts
# ROM Safety Functions

from collections import Counter
from hashlib import sha256
from dataclasses import dataclass, field
from bisect import bisect_right

from core import Sequence, NAMES
from transport import loop_bounds


# ----------------------------------------------------
# Limits and Commands
# ----------------------------------------------------
MAX_BYTES = 65535
MAX_EVENTS = 200000
MAX_TICKS = 1000000

# supported commands from the native music library and existing editor. E6/E8 are basically retained as opaque controls.
COMMANDS = set(range(0xc1, 0xca)) | {0xce, 0xdd, 0xe0, 0xe1, 0xe2, 0xe6, 0xe7, 0xe8, 0xff} | set(range(0xd0, 0xdc))
CONTROLLERS = {
	0xc1: 0,
	0xc2: 0,
	0xc3: 0,
	0xc4: 0,
	0xc5: 0,
	0xc6: 0,
	0xc7: 64,
	0xc8: 64,
	0xc9: 0,
	0xe1: 0,
	0xe2: 0,
	0xe7: 0,
}


# ----------------------------------------------------
# Validation Report
# ----------------------------------------------------
@dataclass(frozen=True)
class Finding:
	message: str
	fingerprint: str
	notice: bool = False


def finding(code, message, evidence, notice=False, track=None):
	# compare the conditions
	key = sha256(repr((code, track, evidence)).encode('utf8')).hexdigest()
	return Finding(f'Track {track}: {message}' if track is not None else message, key, notice)


@dataclass
class TrackReport:
	track: int
	loop: tuple | None = None
	notes: int = 0
	loop_notes: int = 0
	state_diffs: list = field(default_factory=list)
	findings: list = field(default_factory=list)
	tempos: list = field(default_factory=list)

	def flag(self, code, message, evidence, notice=False):
		self.findings.append(finding(code, message, evidence, notice, self.track))

@dataclass
class Report:
	errors: list = field(default_factory=list)
	warnings: list = field(default_factory=list)
	tracks: list = field(default_factory=list)
	notices: list = field(default_factory=list)
	original_behavior: list = field(default_factory=list)
	findings: list = field(default_factory=list)

	def fingerprints(self):
		return frozenset(f.fingerprint for f in self.findings)

	def classify(self, original=None):
		self.warnings.clear()
		self.notices.clear()
		self.original_behavior.clear()

		for f in self.findings:
			if original is not None and f.fingerprint in original:
				self.original_behavior.append(f.message)
			elif f.notice:
				self.notices.append(f.message)
			else:
				self.warnings.append(f.message)

		return self

	def require(self):
		if self.errors:
			raise ValueError('Oops. Native sequence validation failed:\n' + '\n'.join(self.errors[:12]))
		return self

	def suggest_loop(self):
		ranges = Counter()
		for t in self.tracks:
			if t.loop:
				ranges[t.loop] += max(1, t.loop_notes)
		if not ranges:
			return None

		return min(ranges, key=lambda b: (-ranges[b], b[0], b[1]))


# ----------------------------------------------------
# Native Track Checks
# ----------------------------------------------------
def inspect_track(seq, track, limit):
	# walk native flow past the preview cutoff. same PC + loop state = infinite cycle
	result = TrackReport(track)
	start = seq.pointers[track]
	p = start
	tick = transpose = 0
	starts = [None] * 4
	counters = [0] * 4
	state = CONTROLLERS.copy()

	seen = {}
	occupied = {}
	targets = set()
	trace = []
	notes = []
	cycle = None
	cycle_end = None

	density = Counter()
	opaque = set()
	opaque_events = []

	for _ in range(MAX_EVENTS):
		if not start <= p < limit:
			raise ValueError(f'Oops. Command pointer 0x{p:X} leaves its track')
		if tick > MAX_TICKS:
			raise ValueError('Oops. Native execution exceeds the conservative timing budget')

		key = (p, tuple(starts), tuple(counters))
		if cycle is None and key in seen:
			entry_tick, entry_order, entry_note, entry_transp = seen[key]
			period = tick - entry_tick
			if period <= 0:
				raise ValueError('Oops. Infinite loop has no elapsed time')
			if transpose != entry_transp:
				raise ValueError('Oops. Infinite loop accumulates transposition')

			cycle = (key, entry_tick, tick, entry_note, len(notes))
			cycle_end = tick + period
			result.loop = (entry_tick, tick)
		elif cycle is not None and key == cycle[0] and tick == cycle_end:
			# compare equivalent sounding notes and their absolute controller state
			_, a, b, i, j = cycle
			first = notes[i:j]
			second = notes[j:]
			left = [(n[0] - a, *n[1:4]) for n in first]
			right = [(n[0] - b, *n[1:4]) for n in second]
			if left != right:
				raise ValueError('Oops. Loop note timing or pitch changes on repetition')

			break

		if cycle is None:
			seen[key] = (tick, len(trace), len(notes), transpose)

		e = seq.event(p)
		end = p + len(e.raw)
		if end > limit:
			raise ValueError(f'Oops. Truncated command at 0x{p:X} crosses a track boundary')

		for address in range(p, end):
			if occupied.setdefault(address, p) != p:
				raise ValueError(f'Oops. Jump enters the middle of a command at 0x{address:X}')
		op = e.raw[0]
		value = e.value
		trace.append((tick, e))
		p = end

		if op < 0x80:
			tick += value
		elif op < 0xc0:
			pitch = value + transpose
			if not 0 <= pitch <= 127 or not 0 <= e.duration <= 65535:
				raise ValueError(f'Oops. Invalid note pitch/duration at 0x{e.offset:X}')

			notes.append((tick, pitch, e.duration, op & 63, state.copy()))
			density[tick] += 1
		elif op not in COMMANDS:
			raise ValueError(f'Oops. Unsupported native command 0x{op:02X} at 0x{e.offset:X}')
		elif op in CONTROLLERS:
			if op == 0xc1:
				if not value:
					raise ValueError('Oops. Tempo is zero')
				result.tempos.append((tick, value))

			if op == 0xc2 and value != 0:
				raise ValueError(f'Oops. Unsupported native music bank {value}; only bank 0 is verified')
			if op == 0xc4 and not 0 <= value <= 61:
				raise ValueError(f'Oops. Invalid bank 0 instrument ID {value}')
			if op in (0xc5, 0xc6, 0xc7, 0xc8, 0xe1, 0xe2) and value > 127:
				raise ValueError(f'Oops. Controller 0x{op:02X} exceeds 127')

			state[op] = value
		elif op == 0xdd:
			transpose += value if value < 128 else value - 256
		elif 0xd0 <= op <= 0xd3:
			starts[op - 0xd0] = p
		elif 0xd4 <= op <= 0xd7:
			i = op - 0xd4
			if starts[i] is None:
				raise ValueError('Oops. Loop end has no matching start')

			if value == 0:
				p = starts[i]
				targets.add(p)
			else:
				counters[i] -= 1
				if counters[i] != 0:
					if counters[i] < 0:
						counters[i] = value
					p = starts[i]
					targets.add(p)
		elif 0xd8 <= op <= 0xdb:
			i = op - 0xd8
			if starts[i] is None:
				raise ValueError('Oops. Loop break has no matching start')

			# check even a branch not taken during this particular pass
			targets.add(p + value)
			if counters[i] == 1:
				counters[i] = 0
				p += value
		elif op == 0xce:
			p += value if value < 32768 else value - 65536
			targets.add(p)
			if p >= end:
				raise ValueError('Oops. Forward CE jumps are not supported for safe export')
		elif op == 0xff:
			if cycle is not None:
				raise ValueError('Oops. Loop unexpectedly terminates')
			break
		elif op in (0xe6, 0xe8):
			if (op == 0xe6 and value != 29) or (op == 0xe8 and not 0 <= value <= 116):
				raise ValueError(f'Oops. Opaque native command {op:02X} has an unverified value {value}')
			opaque.add(op)
			opaque_events.append((tick, op, value))
	else:
		raise ValueError('Oops. Native event budget exceeded')

	# decode skipped command boundaries too, to catch jumps into command data
	furthest = max(occupied) + 1
	boundaries = set()
	p = start
	while p < furthest:
		boundaries.add(p)
		p += len(seq.event(p).raw)

	if p != furthest or any(x not in boundaries for x in targets):
		raise ValueError('Oops. Loop/jump target is not a valid command boundary')
	if any(occupied[x] not in boundaries for x in occupied):
		raise ValueError('Oops. Track executes a non-command boundary')

	result.notes = len(notes) if cycle is None else cycle[4]
	if cycle is not None:
		# show the actual infinite loop bounds, not a phase inside a finite loop
		bounds = loop_bounds(trace)
		if bounds is None:
			raise ValueError("Infinite control flow has no supported loop boundary")

		result.loop = bounds
		a, b = bounds
		period = b - a
		first = [n for n in notes if a <= n[0] < b]
		second = [n for n in notes if b <= n[0] < b + period]
		result.notes = sum(n[0] < b for n in notes)
		result.loop_notes = len(first)

		# compare both native repeats from the real loop start, including any prefix
		left = [(n[0] - a, *n[1:4]) for n in first]
		right = [(n[0] - b, *n[1:4]) for n in second]
		if left != right:
			result.flag('repeat', 'Native repeat differs in note timing or pitch. Inspect loop boundaries.', (bounds, left, right))
		changed = set()
		differences = []

		for x, y in zip(first, second):
			if x[:4] == (y[0] - period, *y[1:4]):
				diff = tuple((op, v, y[4][op]) for op, v in sorted(x[4].items()) if y[4][op] != v)
				changed.update(op for op, _, _ in diff)
				if diff:
					differences.append((x[:4], diff))

		result.state_diffs = [f'{NAMES.get(op, "Controller")} ({op:02X})' for op in sorted(changed)]
		if changed:
			result.flag('loop_state', 'Loop controller state differs at sounding notes: ' + ', '.join(result.state_diffs), (bounds, differences))
		if not first and any(n[0] < a for n in notes):
			result.flag('silent_loop', 'Loop is silent after earlier notes.', bounds, notice=True)

		crossing = [n[:4] for n in notes if n[0] < a < n[0] + n[2] or a <= n[0] < b < n[0] + n[2]]
		if crossing:
			result.flag('sustain', 'A note sustains across a loop boundary.', (bounds, crossing), notice=True)

	if density and max(density.values()) > 16:
		result.flag('density', 'More than 16 note commands at one tick.', sorted((t, n) for t, n in density.items() if n > 16))
	if opaque:
		result.flag('opaque', 'Contains retained opaque native commands: ' + ', '.join(f'{v:02X}' for v in sorted(opaque)), opaque_events, notice=True)
	return result


# ----------------------------------------------------
# Sequence Checks
# ----------------------------------------------------
def validate(data, original=None):
	# validate pointers, limits, commands and loop behavior without changing bytes
	report = Report()
	try:
		if not 33 <= len(data) <= MAX_BYTES:
			raise ValueError('Oops. Sequence must be 33-65,535 bytes')
		seq = Sequence(data)
		pointers = sorted(seq.pointers.values())
		if len(set(pointers)) != len(pointers):
			raise ValueError('Oops. Shared track pointers are not supported for safe export')

		for t, p in seq.pointers.items():
			index = bisect_right(pointers, p)
			limit = pointers[index] if index < len(pointers) else len(data)

			try:
				tr = inspect_track(seq, t, limit)
				# the existing decoder must also be able to preview the data
				seq.timeline(t)
				report.tracks.append(tr)
				report.findings.extend(tr.findings)
			except (ValueError, IndexError, OverflowError) as exc:
				report.errors.append(f'Track {t}: {exc}')
	except (ValueError, IndexError, OverflowError) as exc:
		report.errors.append(str(exc))

	# C1 is global, not an independent tempo for each native channel
	tempo_tracks = [t.track for t in report.tracks if t.tempos]
	if len(tempo_tracks) > 1:
		report.findings.append(finding('tempo_tracks', 'Tempo commands occur on multiple tracks (' + ', '.join(map(str, tempo_tracks)) + ').', [(t.track, t.tempos) for t in report.tracks if t.tempos]))
	by_tick = {}

	for t in report.tracks:
		for tick, value in t.tempos:
			by_tick.setdefault(tick, set()).add(value)
	conflicts = [(tick, sorted(values)) for tick, values in sorted(by_tick.items()) if len(values) > 1]

	if conflicts:
		details = '; '.join(f'Tick {tick}: {", ".join(map(str, values))}' for tick, values in conflicts[:8])
		report.findings.append(finding('tempo_conflicts', f'Conflicting tempo commands at {len(conflicts)} tick(s). {details}. Preview uses last command in track order. Game priority may differ.', (conflicts, [(t.track, t.tempos) for t in report.tracks if t.tempos])))
	ranges = {t.loop for t in report.tracks if t.loop}

	if len(ranges) > 1:
		report.findings.append(finding('loop_ranges', 'Different native loop ranges. Shorter repeating patterns may be intentional.', [(t.track, t.loop) for t in report.tracks if t.loop], notice=True))
	if ranges and any(t.loop is None and t.notes for t in report.tracks):
		report.findings.append(finding('finite_tracks', 'Finite tracks coexist with repeating tracks. Some parts may not preview after the intro.', [(t.track, t.loop) for t in report.tracks if t.loop or t.notes], notice=True))
	return report.classify(original)


# ----------------------------------------------------
# Loop repair
# ----------------------------------------------------
def synchronize(seq, start, end, include_finite=False):
	# repair affected tracks only. use chosen bounds, not the preview length
	import struct
	from dataclasses import replace
	from structure import records, encode_track, reset_records, state_before, dedup_tempos, MAX_TICKS

	if not 0 <= start < end <= MAX_TICKS:
		raise ValueError('Oops. Choose a positive loop within 100,000 ticks')
	report = validate(seq.bytes()).require()
	blocks = {}
	want_ctrls = {}
	changed = []
	clipped = 0

	removed = 0
	pointers = sorted(seq.pointers.values())

	for tr in report.tracks:
		t = tr.track
		p = seq.pointers[t]
		index = bisect_right(pointers, p)
		limit = pointers[index] if index < len(pointers) else len(seq.data)

		if (tr.loop is None and not include_finite) or (tr.loop == (start, end) and not tr.state_diffs):
			blocks[t] = bytes(seq.data[p:limit])
			continue
		items = records(seq, t, end)
		bounded = []

		for item in items:
			if item.pitch is not None:
				boundary = start if item.tick < start else end
				duration = min(item.duration, boundary - item.tick)
				if duration != item.duration:
					clipped += 1
				item = replace(item, duration=duration)

			bounded.append(item)

		# report discarded onsets in the old first native arrangement only
		old_notes, _ = seq.timeline(t, until_tick=tr.loop[1] if tr.loop else None)
		removed += sum(n.tick >= end for n in old_notes)
		bounded = dedup_tempos(bounded)
		controls = [(r.tick, r.raw) for r in bounded if r.pitch is None]
		resets = [(r.tick, r.raw) for r in reset_records(bounded, start, start, state_before(bounded, end))]
		intro = [x for x in controls if x[0] < start]
		body = resets + [x for x in controls if x[0] >= start]

		want_ctrls[t] = intro + [(tick + i * (end - start), raw) for i in range(3) for tick, raw in body]
		block = encode_track(bounded, end, start)
		blocks[t] = block
		changed.append(t)

	data = bytearray(bytes([seq.data[0]]) + bytes(32))
	for t in seq.pointers:
		if len(data) > MAX_BYTES:
			raise ValueError('Oops. Synchronized sequence exceeds native size limit')
		struct.pack_into('>H', data, 1 + 2 * (t - 1), len(data))
		data.extend(blocks[t])

	candidate = Sequence(data)
	final = validate(data).require()

	for tr in final.tracks:
		t = tr.track
		if t not in changed:
			continue
		if tr.loop != (start, end):
			raise ValueError(f'Oops. Track {t}: synchronized loop failed verification')

		original, _ = seq.timeline(t, until_tick=end)
		period = end - start

		def signature(n, shift=0):
			boundary = start if n.tick < start else end
			return (
				n.tick + shift,
				n.pitch,
				min(n.duration, boundary - n.tick),
				n.velocity,
				n.bank,
				n.program,
			)

		expected = [signature(n) for n in original]
		for i in (1, 2):
			expected.extend(signature(n, period * i) for n in original if n.tick >= start)
		actual, trace = candidate.timeline(t, until_tick=end + 2 * period)
		if [(n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program) for n in actual] != expected:
			raise ValueError(f'Oops. Track {t}: synchronized note round-trip failed')

		controls = [(tick, event.raw) for tick, event in trace if event.raw[0] >= 0xc0 and event.raw[0] != 0xff and not 0xd0 <= event.raw[0] <= 0xdb]
		if controls != want_ctrls[t]:
			raise ValueError(f'Oops. Track {t}: synchronized controller round-trip failed')
		if tr.state_diffs:
			raise ValueError(f'Oops. Track {t}: loop controller state could not be restored safely')

	return candidate, changed, clipped, removed
