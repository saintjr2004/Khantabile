# Khantabile by jay_ts
# Track Arrangement Function

import struct

from core import Sequence
from safety import validate, MAX_BYTES
from structure import layout, rest

MAX_TRACKS = 16

def arrange_tracks(seq, order):

	"""
    Rebuild the 16-slot native header and copy retained track blocks 1:1.
    order contains existing track IDs, with at most one None for a new track.
    """
    
	order = list(order)
	retained = [t for t in order if t is not None]
	if not 1 <= len(order) <= MAX_TRACKS:
		raise ValueError('A song must have between 1 and 16 tracks.')
	if len(set(retained)) != len(retained) or any(t not in seq.pointers for t in retained) or order.count(None) > 1:
		raise ValueError('Invalid track arrangement.')

	validate(seq.bytes()).require()
	addresses = sorted(seq.pointers.values())
	ends = dict(zip(addresses, addresses[1:] + [len(seq.data)]))
	out = bytearray(bytes([seq.data[0]]) + bytes(32))
	out.extend(seq.data[33:addresses[0]])

	for i, t in enumerate(order, 1):
		if len(out) >= MAX_BYTES:
			raise ValueError('Track arrangement exceeds the native 65,535-byte limit.')
		struct.pack_into('>H', out, 1 + 2 * (i - 1), len(out))
		if t is None:
			out.extend(b'\xc2\x00\xc4\x16\xc6\x50' + rest(max(192, layout(seq).end)) + b'\xff')
		else:
			start = seq.pointers[t]
			out.extend(seq.data[start:ends[start]])

	validate(out).require()
	return Sequence(out)
