# Khantabile by jay_ts
# SoundFont Validation

import hashlib
import struct
from pathlib import Path

from tuning import chunks

# SHA-256 of the HFTF soundfont extracted from VGMTrans.
HFTF_SF2_SHA256 = '039c3062cc76dd654a447a7f4303e17ce9247c77d67861a21e2004677b625676'
HFTF_SF2_SIZE = 8494684
INVALID_SOUNDFONT_MESSAGE = (
	'This is not an HFTF SoundFont. Please see the README file for instructions'
	'on obtaining a working HFTF SoundFont.'
)

class InvalidHFTFSoundFont(ValueError):
	pass

# Read the soundfont and check if it is byte identical
def read_hftf_soundfont(path):
	with Path(path).open('rb') as f:
		data = f.read(HFTF_SF2_SIZE + 1)
	if (len(data) != HFTF_SF2_SIZE or data[:4] != b'RIFF'
			or data[8:12] != b'sfbk'
			or struct.unpack_from('<I', data, 4)[0] != len(data) - 8):
		raise InvalidHFTFSoundFont(INVALID_SOUNDFONT_MESSAGE)

	# VGMTrans stamps. every byte, including sample data and instrument tables, must match.
	normalized = bytearray(data)
	try:
		for kind, pos, size in chunks(data, 12, len(data)):
			if kind == b'LIST' and data[pos:pos + 4] == b'INFO':
				for key, start, length in chunks(data, pos + 4, pos + size):
					if key == b'ICRD':
						normalized[start:start + length] = bytes(length)
	except (ValueError, struct.error) as exc:
		raise InvalidHFTFSoundFont(INVALID_SOUNDFONT_MESSAGE) from exc

	if hashlib.sha256(normalized).hexdigest() != HFTF_SF2_SHA256:
		raise InvalidHFTFSoundFont(INVALID_SOUNDFONT_MESSAGE)
	return data
