# Khantabile by jay_ts
# Tuning Correction Functions

import struct
from pathlib import Path

# known instrument regions with incorrect fine tuning
REGIONS = {(f'Instr bnk 0 num {n}', f'Sample {s}'): (old, bias)
			for n, s, old, bias in [
				(12, 15, 63, 80),
				(49, 54, -99, -127),
				(53, 24, -47, -60),
				(54, 25, -47, -60),
			]}

# read RIFF chunks and account for padding
def chunks(data, start, end):
	while start + 8 <= end:
		name, size = struct.unpack_from('<4sI', data, start)
		p = start + 8

		if p + size > end:
			raise ValueError('Oops. Truncated SoundFont chunk')

		yield name, p, size
		start = p + size + (size & 1)

	if start != end:
		raise ValueError('Oops. Invalid SoundFont chunk alignment')

# correct tuning discrepancies between the SF2 and CPS-3
def fix_sf2(data):
	if len(data) < 12 or data[:4] != b'RIFF' or data[8:12] != b'sfbk':
		raise ValueError('Oops. Not a SoundFont2 file')

	end = 8 + struct.unpack_from('<I', data, 4)[0]
	if end > len(data):
		raise ValueError('Oops. Truncated SoundFont')

	pdta = next(((p + 4, p + n) for k, p, n in chunks(data, 12, end) if k == b'LIST' and data[p:p + 4] == b'pdta'), None)
	if pdta is None:
		raise ValueError('Oops. Missing SoundFont preset data')

	table = {k: (p, n) for k, p, n in chunks(data, *pdta)}

	def read(k, fmt):
		p, n = table[k]
		return list(struct.iter_unpack(fmt, data[p:p + n]))

	inst = read(b'inst', '<20sH')
	bags = read(b'ibag', '<HH')
	gens = read(b'igen', '<Hh')
	samples = read(b'shdr', '<20sIIIIIBbHH')

	def name(raw):
		return raw.split(b'\0', 1)[0].decode('ascii', 'replace')

	matched = {}

	# look for the affected instrument regions
	for (label, first), (_, last) in zip(inst, inst[1:]):
		for b in range(first, last):
			lo, hi = bags[b][0], bags[b + 1][0]

			ids = [v for op, v in gens[lo:hi] if op == 53]
			if len(ids) != 1 or not 0 <= ids[0] < len(samples) - 1:
				continue

			key = (name(label), name(samples[ids[0]][0]))
			if key not in REGIONS:
				continue

			fine = [(i, v) for i, (op, v) in enumerate(gens[lo:hi], lo) if op == 52]
			if len(fine) != 1 or key in matched:
				return bytes(data), []

			old, bias = REGIONS[key]
			target = round(bias * 100 / 256)

			if fine[0][1] not in (old, target):
				return bytes(data), []

			matched[key] = (fine[0][0], fine[0][1], target)

	# don't patch unless all expected regions are found
	if matched.keys() != REGIONS.keys():
		return bytes(data), []

	out = bytearray(data)
	changes = []

	for key, (index, old, new) in matched.items():
		if old != new:
			struct.pack_into('<h', out, table[b'igen'][0] + 4 * index + 2, new)
			changes.append((key[0], old, new))

	return bytes(out), changes

# allow standalone SF2 correction from the command line
if __name__ == '__main__':
	import argparse

	p = argparse.ArgumentParser(description=__doc__)
	p.add_argument('source', type=Path)
	p.add_argument('output', type=Path)
	a = p.parse_args()

	data, changes = fix_sf2(a.source.read_bytes())
	a.output.write_bytes(data)
	print(changes or 'No recognized uncorrected regions')