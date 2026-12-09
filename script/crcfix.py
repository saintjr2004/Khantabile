# Khantabile by jay_ts
# CRC32 Correction Algorithm

from zlib import crc32

# correct CRC32 via 4-byte padding so that fightcade actually
# loads the rom in both offline and online matches.
def fix_crc32(data, target, offset):
	if not 0 <= offset <= len(data) - 4:
		raise ValueError('Oops. CRC correction offset outside SIMM')

	# skip if CRC already matches
	base = crc32(data)
	if base == target:
		return bytes(data)

	buf = bytearray(data)
	basis = {}

	# find how the 32 bits affects CRC
	for i in range(32):
		j, bit = offset + i // 8, 1 << (i % 8)
		buf[j] ^= bit
		v = crc32(buf) ^ base
		buf[j] ^= bit
		mask = 1 << i

		# build independent CRC changes
		while v:
			k = v.bit_length() - 1
			if k not in basis:
				basis[k] = (v, mask)
				break
			w, m = basis[k]
			v ^= w
			mask ^= m

	# determine which bits need to be flipped
	v, mask = target ^ base, 0
	while v:
		k = v.bit_length() - 1
		if k not in basis:
			raise ValueError('Oops. CRC32 correction has no solution')

		w, m = basis[k]
		v ^= w
		mask ^= m

	# apply 4-byte padding correction
	# I like this method
	for i in range(4):
		buf[offset + i] ^= (mask >> (8 * i)) & 255

	# make sure the CRC matches before returning
	if crc32(buf) != target:
		raise ValueError('Oops. CRC32 correction verification failed')

	return bytes(buf)