# Khantabile by jay_ts
# Song Structure Editing Functions

from dataclasses import dataclass, replace
import struct
import math

from core import Sequence, compress_runs
from transport import loop_bounds, tempo_events, initial_bpm, BPM_FACTOR


# ----------------------------------------------------
# Limits and Native State
# ----------------------------------------------------
MAX_TICKS = 100000

# known absolute controller state. Tempo is handled separately. E0 is an action
DEFAULT = {0xc2: 0, 0xc3: 0, 0xc4: 0, 0xc5: 0, 0xc6: 0, 0xc7: 64, 0xc8: 64, 0xe1: 0, 0xe2: 0, 0xe7: 0}

@dataclass(frozen=True)
class Layout:
	end: int
	loop: int | None
	tracks: dict


@dataclass(frozen=True)
class Record:
	tick: int
	raw: bytes
	pitch: int | None = None
	duration: int = 0


# ----------------------------------------------------
# Arrangement and Tempo
# ----------------------------------------------------
def layout(seq):
	tracks = {}
	ends = []
	periods = []

	for t in seq.pointers:
		notes, events = seq.timeline(t)
		b = loop_bounds(events)
		tracks[t] = b
		if b:
			ends.append(b[1])
			periods.append(b[1] - b[0])
		else:
			ends.append(max([events[-1][0]] + [n.tick + max(1, n.duration) for n in notes]))

	end = max(ends)
	loop = max(0, end - max(periods)) if periods else None
	return Layout(end, loop, tracks)

# tempo functions. set initial tempo and change the tempo itself.
def tempo(seq):
	return initial_bpm(tempo_events({t: seq.timeline(t, loop_passes=1) for t in seq.pointers}))

def change_tempo(seq, bpm):
	if not math.isfinite(bpm) or not 1 <= bpm <= 1000:
		raise ValueError('Oops. BPM must be 1-1000')
	if not any(tick == 0 and e.raw[0] == 0xc1 and e.value
		for t in seq.pointers for tick, e in seq.timeline(t, loop_passes=1)[1]):
		raise ValueError('Oops. No initial native tempo at tick 0; cannot safely scale the default tempo')

	ratio = bpm / tempo(seq)
	data = bytearray(seq.data)
	offsets = {e.offset: e.value for t in seq.pointers for _, e in seq.timeline(t)[1] if e.raw[0] == 0xc1}
	if not offsets:
		raise ValueError('Oops. No native tempo commands found; cannot safely scale tempo')

	for o, v in offsets.items():
		value = round(v * ratio)
		if not 1 <= value <= 65535:
			raise ValueError('Oops. Native tempo exceeds 16-bit range')

		struct.pack_into('>H', data, o + 1, value)

	return Sequence(data)


# ----------------------------------------------------
# Track Records
# ----------------------------------------------------
def records(seq, t, end):
	notes, trace = seq.timeline(t, until_tick=end)
	it = iter(notes)
	out = []

	for tick, e in trace:
		op = e.raw[0]
		if op == 0xcc:
			raise ValueError('Oops. Unknown native jump command CC; structure editing is unsafe for this song')

		if e.kind == 'Note':
			n = next(it)
			# bake transpose into pitch so it does not accumulate on repeat
			out.append(Record(tick, e.raw, n.pitch, min(n.duration, max(0, end - tick))))
		elif op >= 192 and op not in (0xdd, 0xce, 0xff) and not 0xd0 <= op <= 0xdb:
			out.append(Record(tick, e.raw))

	return out

def state_before(items, tick):
	state = {op: bytes([op, v]) for op, v in DEFAULT.items()}
	# 120bpm default
	state[0xc1] = bytes([0xc1]) + round(120 / BPM_FACTOR).to_bytes(2, 'big')
	for r in items:
		if r.tick >= tick:
			break
		if r.pitch is None and r.raw[0] in (*DEFAULT, 0xc1, 0xc9):
			state[r.raw[0]] = r.raw

	return state

def reset_records(items, tick, target, other_state=None):
	# Restore changed, known absolute controllers, not LFO phase/actions.
	desired = state_before(items, tick)
	current = other_state or {}
	used = {r.raw[0] for r in items if r.pitch is None}
	if any(r.tick == tick and r.pitch is None and r.raw[0] == 0xc1 for r in items):
		used.discard(0xc1)

	return [Record(target, raw) for op, raw in sorted(desired.items()) if op in used and current.get(op) != raw]

def dedup_tempos(items):
	# Keep the last executed C1 at each tick, leaving all other records intact
	last = {r.tick: i for i, r in enumerate(items) if r.pitch is None and r.raw[0] == 0xc1}
	return [r for i, r in enumerate(items) if r.pitch is not None or r.raw[0] != 0xc1 or last[r.tick] == i]

def merge_tempos(all_items, loops):
	# Merge global tempo only with matching repeat scope.
	owners = [t for t, items in sorted(all_items.items()) if any(r.pitch is None and r.raw[0] == 0xc1 for r in items)]
	if len(owners) < 2 or len({loops[t] for t in owners}) != 1:
		return

	owner = next(t for t in sorted(all_items) if loops[t] == loops[owners[0]])
	tempos = [r for t in owners for r in all_items[t] if r.pitch is None and r.raw[0] == 0xc1]
	tempos = dedup_tempos(sorted(tempos, key=lambda r: r.tick))
	for t in owners:
		all_items[t] = [r for r in all_items[t] if r.pitch is not None or r.raw[0] != 0xc1]

	all_items[owner] = sorted(tempos + all_items[owner], key=lambda r: r.tick)


# ----------------------------------------------------
# Native Encoding
# ----------------------------------------------------
def rest(n):
	if n < 0:
		raise ValueError('Oops. Non-monotonic event times')
	if not n:
		return b''

	parts = [n & 127]
	n >>= 7
	while n:
		parts.append(n & 127)
		n >>= 7

	return bytes(reversed(parts))

def note_raw(r):
	if r.pitch is None:
		return r.raw
	if not 0 <= r.pitch <= 127 or not 0 <= r.duration <= 65535:
		raise ValueError('Oops. Native note outside supported range')

	width = max(1, (r.duration.bit_length() + 6) // 7)
	return bytes([r.raw[0], r.pitch] + [((r.duration >> (7 * j)) & 127) | (128 if j else 0) for j in reversed(range(width))])

def encode_section(items, start, end, reserved=0):
	tokens = []
	now = start

	for r in items:
		delta = rest(r.tick - now)
		if delta:
			tokens.append(delta)
		tokens.append(note_raw(r))
		now = r.tick

	delta = rest(end - now)
	if delta:
		tokens.append(delta)
	return compress_runs(tokens, [reserved] * len(tokens))

def encode_track(items, end, loop):
	if loop is None:
		return encode_section(items, 0, end) + b'\xff'
	pre = [r for r in items if r.tick < loop]
	body = [r for r in items if r.tick >= loop]

	# reserve D0 for the infinite loop, restore entry state, use other slots for compression
	resets = reset_records(items, loop, loop, state_before(items, end))
	body = resets + body
	return encode_section(pre, 0, loop) + b'\xd0' + encode_section(body, loop, end, 1) + b'\xd4\x00\xff'


# ----------------------------------------------------
# Arrangement Edits
# ----------------------------------------------------
def transform(items, op, a, b, end):
	if op == 'insert':
		# empty inserted interval and clip a sustaining note crossing the seam
		return [replace(r, tick=r.tick + b) if r.tick >= a else replace(r, duration=min(r.duration, a - r.tick)) if r.pitch is not None else r for r in items]

	if op == 'remove':
		out = []
		seam = []
		after = []

		for r in items:
			if r.tick < a:
				if r.pitch is not None and r.tick + r.duration > a:
					duration = max(a - r.tick, r.duration - (b - a)) if r.tick + r.duration > b else a - r.tick
					r = replace(r, duration=duration)
				out.append(r)
			elif r.tick < b:
				# keep seam controls (inst/tempo/vol), not removed notes
				if r.pitch is None:
					seam.append(replace(r, tick=a))
			else:
				after.append(replace(r, tick=r.tick - (b - a)))

		return out + seam + after

	if op == 'duplicate':
		delta = b - a
		out = transform(items, 'insert', b, delta, end)

		# restore source entry state at the copy and end state follows naturally
		reset = reset_records(items, a, b, state_before(items, b))
		copy = [replace(
			r,
			tick=r.tick + delta,
			duration=min(r.duration, b - r.tick) if r.pitch is not None else 0,
		) for r in items if a <= r.tick < b]

		return sorted(out + reset + copy, key=lambda r: r.tick)

	if op == 'length':
		if a >= end:
			return items
		return [replace(r, duration=min(r.duration, a - r.tick)) if r.pitch is not None else r for r in items if r.tick < a]

	return items

def restructure(seq, operation, a, b=None):

	"""
    Operations use absolute ticks within the first synchronized arrangement.
    Returns (new Sequence, Layout). Does NOT mutate the donor on failure.
    """
    
	old = layout(seq)
	end = old.end
	loop = old.loop
	if operation == 'loop_end' and loop is not None and a > end:
		end = a
	if end <= 0 or end > MAX_TICKS:
		raise ValueError('Oops. Arrangement length outside supported range')

	if operation == 'insert':
		if not 0 <= a <= end or b is None or b <= 0:
			raise ValueError('Oops. Choose an insertion tick within the arrangement and a positive length')
		newend = end + b
		newloop = loop + b if loop is not None and a < loop else loop
	elif operation in ('remove', 'duplicate'):
		if b is None or not 0 <= a < b <= end:
			raise ValueError('Oops. Range must be within the arrangement')
		delta = b - a

		if operation == 'remove':
			newend = end - delta
			newloop = None if loop is None else loop if loop < a else a if loop < b else loop - delta
		else:
			newend = end + delta
			newloop = loop + delta if loop is not None and b < loop else loop
	elif operation == 'length':
		if a <= 0:
			raise ValueError('Oops. Song length must be positive')
		newend = a
		newloop = loop
	elif operation == 'loop_start':
		newend = end
		newloop = a
	elif operation == 'loop_end':
		if not 0 < a <= end:
			raise ValueError('Oops. Loop end must be within the arrangement; extend song length first if needed')
		newend = a
		newloop = loop if loop is not None else 0
	else:
		raise ValueError('Oops. Unknown structure operation')

	if not 0 < newend <= MAX_TICKS or newloop is not None and not 0 <= newloop < newend:
		raise ValueError('Oops. Invalid song length or loop boundaries')
	all_items = {}
	blocks = {}
	loops = {}

	for t in seq.pointers:
		items = records(seq, t, end)
		if operation == 'loop_end':
			items = transform(items, 'length', a, None, end)
		else:
			items = transform(items, operation, a, b, end)

		# clip notes at the new loop/end. do not retrigger at the cut
		if newloop is not None:
			items = [replace(r, duration=min(r.duration, newloop - r.tick)) if r.pitch is not None and r.tick < newloop < r.tick + r.duration else r for r in items]
		items = [replace(r, duration=min(r.duration, newend - r.tick)) if r.pitch is not None else r for r in items if r.tick < newend]
		all_items[t] = dedup_tempos(items)

		# preserve finite tracks unless the user explicitly creates a global loop
		trackloop = newloop if old.tracks[t] is not None or operation in ('loop_start', 'loop_end') else None
		loops[t] = trackloop

	merge_tempos(all_items, loops)
	for t, items in all_items.items():
		blocks[t] = encode_track(items, newend, loops[t])
	out = bytearray(bytes([seq.data[0]]) + bytes(32))

	for t, block in blocks.items():
		if len(out) > 65535:
			raise ValueError('Oops. Arrangement exceeds the native 16-bit track pointer range')
		struct.pack_into('>H', out, 1 + 2 * (t - 1), len(out))
		out.extend(block)

	if len(out) > 65535:
		raise ValueError('Oops. Arrangement exceeds conservative 64 KB native size limit')
	candidate = Sequence(out)

	# verify notes through 3 passes and raw controls on pass 1, including restores
	for t, items in all_items.items():
		lp = loops[t]
		base = []
		bank = program = 0

		for r in items:
			if r.pitch is not None:
				base.append((r.tick, r.pitch, r.duration, int((r.raw[0] & 63) / 63 * 127), bank, program))
			elif r.raw[0] == 0xc2:
				bank = r.raw[1] * 2
			elif r.raw[0] == 0xc4:
				program = r.raw[1]

		exp = base[:]
		if lp is not None:
			period = newend - lp
			for i in (1, 2):
				exp.extend((tick + period * i, p, d, v, bank, program) for tick, p, d, v, bank, program in base if tick >= lp)

		cutoff = newend + (newend - lp) * 2 if lp is not None else newend
		ns, ev = candidate.timeline(t, until_tick=cutoff)
		actual = [(n.tick, n.pitch, n.duration, n.velocity, n.bank, n.program) for n in ns]
		if actual != exp:
			raise ValueError(f'Oops. Track {t}: native timing/note round-trip failed')

		want_ctrls = [(r.tick, r.raw) for r in items if r.pitch is None]
		if lp is not None:
			before = [x for x in want_ctrls if x[0] < lp]
			after = [x for x in want_ctrls if x[0] >= lp]
			want_ctrls = before + [(r.tick, r.raw) for r in reset_records(
				items,
				lp,
				lp,
				state_before(items, newend),
			)] + after

		if lp is not None:
			period = newend - lp
			first_ctrls = want_ctrls[:]
			for i in (1, 2):
				want_ctrls.extend((tick + period * i, raw) for tick, raw in first_ctrls if tick >= lp)

		actual_ctrls = [(tick, e.raw) for tick, e in ev if tick < cutoff and e.raw[0] >= 192 and e.raw[0] != 0xff and not 0xd0 <= e.raw[0] <= 0xdb]
		if actual_ctrls != want_ctrls:
			raise ValueError(f'Oops. Track {t}: native control round-trip failed')
		if lp is not None and loop_bounds(candidate.timeline(t)[1]) != (lp, newend):
			raise ValueError(f'Oops. Track {t}: loop boundary round-trip failed')

	return candidate, layout(candidate)
