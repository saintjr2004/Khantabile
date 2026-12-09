# Khantabile by jay_ts
# Instrument Names

NAMES = {
	0: 'High Kick',
	1: 'Low Kick',
	2: 'Electric Kick',
	3: 'Acoustic Snare (Open)',
	4: 'Acoustic Snare (Closed)',
	5: 'Electric Snare',
	6: 'Toms',
	7: 'Hi-Hat',
	8: 'Crash Cymbal',
	9: 'Tambourine',
	10: 'Cowbell',
	11: 'Maraca',
	12: 'Orchestra Hit',
	13: 'Bass Snaps',
	14: 'Timpani',
	15: 'Ride Cymbal',
	16: 'Fingered Bass',
	17: 'Synth Bass',
	18: 'Nylon Guitar',
	19: 'Distortion Guitar',
	20: 'Rock Guitar',
	21: 'Clean Guitar',
	22: 'Piano #1',
	23: 'Piano #2',
	24: 'Electric Piano #1',
	25: 'Electric Piano #2',
	26: 'Crystal Synth',
	27: 'Rock Organ #1',
	28: 'Rock Organ #2',
	29: 'Chorused Pluck',
	30: 'Xylophone',
	31: 'Synth Brass Lead',
	32: 'Trumpet',
	33: 'Synth Brass #1',
	34: 'Synth Brass #2',
	35: 'Tenor Sax',
	36: 'Jazz Guitar',
	37: 'Strings #1',
	38: 'Strings #2',
	39: 'Sharp Hi-Hat',
	40: 'Congas',
	41: 'Sleigh Bells',
	42: 'Scraper',
	43: 'Record Scratch',
	44: 'Synth Lead',
	45: 'Clarinet',
	46: 'Choir',
	47: 'Long Strings',
	48: 'Low Congo Beat',
	49: 'Smooth Horn',
	50: 'Classical Guitar #1',
	51: 'Classical Guitar #2',
	52: 'Bongo Drums',
	53: 'Soft Clean Guitar #1',
	54: 'Soft Clean Guitar #2',
	55: 'Harmonica',
	56: 'Church Organ',
	57: 'Triangle',
	58: 'Triangle',
	59: 'Reverse Cymbal',
	60: 'Space Sound',
	61: 'Vibraslap',
}

# available native presets (bank 1 has two unused IDs)
CATALOG = {
	0: frozenset(NAMES),
	1: frozenset(range(128)) - {80, 118},
}

"""
functions to get instrument name, any instrument changes, and
grabbing the initial assignments of the instrument.
"""

def name(bank, program):
	return NAMES.get(program, 'Unnamed') if bank == 0 else 'Unnamed'

def sections(events):
	bank = program = 0
	offset = None
	result = [(0, bank, program, offset)]

	for tick, e in events:
		if e.kind == 'Bank':
			bank = e.value
		elif e.kind == 'Instrument':
			program = e.value
			offset = e.offset
		else:
			continue

		result.append((tick, bank, program, offset))

	return result

def changes(events):
	result = []
	previous = None

	for tick, bank, program, offset in sections(events):
		if offset is None:
			continue

		# only include changes to bank or program
		if previous is not None and (bank, program) != previous:
			result.append((tick, bank, program, offset))

		previous = (bank, program)

	return result