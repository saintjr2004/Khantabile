# Khantabile by jay_ts
# ROM Reader
# Borrowed from VGMTrans 1.3 CPS2Scanner, MAMELoader, and CPS3Decrypt. Thanks!

from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import argparse
from copy import copy
import hashlib
import os
import struct
import tempfile
import zipfile
from zlib import crc32

from core import Sequence
from safety import validate
from crcfix import fix_crc32


# ----------------------------------------------------
# ROM layout
# ----------------------------------------------------
BASE = 0x760000
TABLE = BASE + 8
COUNT = 2717
KEY1, KEY2 = 0x23323EE3, 0x03021972
BANK_SIZE = 0x800000
FREE_START = 0x7A4900
CLONE_CRCS = (0x76976231, 0xCEDD78E7, 0x2955B77F, 0x280139D7)

CLEAN_CLONE_SHA = (
	'480aeb275b76c696af5dca7a47b046a48fc2f71f1a11569bd4eb732cab8dfc74',
	'dcbe807fb299cf2aa5d4844bb8ee5c2c2b0e46aeb498aab79b2703dc37943bb9',
	'89bf89aac5db6c59b77d068d658b30378b5baee3ff6cd387dfc2de7550322d84',
	'40f08fcb6eedd85c5812bec65b957c841007cbdbce4a47057d5775b6e58d7cde',
)

CLONE_OTHER = {
	'jojoba-simm2.0': (0x305c4914, 0x200000),
	'jojoba-simm2.1': (0x18af4f3b, 0x200000),
	'jojoba-simm2.2': (0x397e5c9e, 0x200000),
	'jojoba-simm2.3': (0xa9d0a7d7, 0x200000),
	'jojoba_japan_nocd.29f400.u2': (0x4dab19f5, 0x80000),
}

CRC_OFFSET = 0x1FFC00
CRC_START = CRC_OFFSET * 4
CRC_END = CRC_START + 16
FREE_END = CRC_START  # reserve correction bytes. relocation cannot collide

TABLE_SHA = '0ec0c24f9f3e850fe2593900b958021d38596b52681cd74332a58d8cb5e3fecf'

PREFIX_SHA = (
	'd30cbfd82da25439ba10ff45d15ea210696271337a98dbbb9d0a92b0aad56731',
	'cf02b9d412f42b201850eeca103cab18e6edf0115d78d557b7ad457fc184d2b0',
	'dcf0761bef3879fa1ee35ee8efc6f1d96dad4dae48da5caac7f803545bf0c746',
	'28b449392d9672b3dadac16c1e46620d78eab1807196b72a10c6f3d0e5210d09',
)

CLONE_PREFIX_SHA = (
	'70836a6c25911a1523e46ea37892d8dc63d2b14a68ac605c3087cfbdd51cd700',
	'77cf2a6a52cfadd4f10bd662adcff8be5d06ac75d67fd4f61a6684100dc637b4',
	'7f8e4a67cf4322cfc8c682033cae8aef82e79ec465a2e68957413f745d171437',
	'fc0dbef6bf35a587743d9018d2daa296c7881cfda9467beace03e9e885eb67ec',
)


# ----------------------------------------------------
# Music IDs
# ----------------------------------------------------
NAMES = {
	0: 'Opening Title #1',
	1: 'Select Screen',
	2: 'Versus Screen',
	3: 'Victory Screen #1',
	4: 'Victory Screen #2',
	5: 'Continue?',
	6: 'Game Over',
	7: 'Challenger',
	8: 'Jotaro Theme',
	9: 'Kakyoin Theme',
	10: 'Avdol Theme',
	11: 'Polnareff Theme',
	12: 'Joseph Theme',
	13: 'Iggy Theme',
	14: 'Alessi Theme',
	15: 'Chaka Theme',
	16: 'Devo Theme',
	17: 'Midler Theme',
	18: "N'Doul Theme",
	19: 'Death 13 Theme',
	20: 'Vanilla Ice Theme',
	21: 'Shadow Dio Theme',
	22: 'DIO Theme',
	23: 'Story Mode - Map',
	24: 'Story Mode - Chapter',
	25: 'Story Mode - Finale',
	26: 'Story Mode - Before Battle',
	27: 'Story Mode - Introduction (Ally)',
	28: 'Story Mode - Introduction (Enemy)',
	29: 'Story Mode - Introduction (Iggy)',
	30: 'Story Mode - Friendship',
	31: "Story Mode - DIO's Mansion",
	32: 'Story Mode - Introduction (Vanilla Ice)',
	33: 'Story Mode - Death of a Vampire',
	34: 'Story Mode - Escape from DIO',
	35: "Story Mode - DIO's Rebirth",
	36: 'Death of a Friend #1',
	37: 'Last Crusaders Ending',
	38: 'Kakyoin Ending',
	39: 'Avdol Ending',
	40: 'Iggy Ending',
	41: 'DIO Ending',
	42: 'Chaka Ending',
	43: 'Alessi Ending',
	44: 'Devo Ending',
	45: 'Midler Ending',
	46: 'Credits',
	47: 'Rankings',
	48: 'Capcom',
	49: 'Death of a Friend #2',
	50: 'Tarot Reader',
	51: 'Opening Title #2',
	52: 'Hol Horse Theme',
	53: 'Black Polnareff Theme',
	54: 'Hol Horse Ending',
	55: 'Khan/Black Polnareff Ending',
	56: 'Vanilla Ice Ending',
	57: 'Unused',
	58: 'Khan Theme (Goated)',
	59: 'Mariah Theme',
	60: 'Petshop Theme',
	61: 'Rubber Soul Theme',
	62: 'Rubber Soul Theme',
	77: 'Mariah Ending',
	79: 'Petshop Ending',
}
MUSIC_IDS = tuple(range(61)) + (62, 77, 79)


# ----------------------------------------------------
# Cipher and SIMM reader
# ----------------------------------------------------
def sha(data):
	return hashlib.sha256(data).hexdigest()

def crypt(data, offset=BASE):
	# CPS-3 XOR cipher. Input is interleaved, big-endian program bytes.
	if offset % 4 or len(data) % 4:
		raise ValueError('Oops. Cipher range must be 4-byte aligned')
	out = bytearray(data)

	def rol(x, n):
		return ((x << n) | (x >> (16 - n))) & 0xffff

	def mix(x, k):
		y = (x + rol(x, 2)) & 0xffff
		return rol(y, 4) ^ (y & (x ^ k))

	for i in range(0, len(out), 4):
		a = (0x06000000 + offset + i) ^ KEY1
		v = mix((a & 0xffff) ^ 0xffff, KEY2 & 0xffff)
		v = mix(v ^ (a >> 16) ^ 0xffff, KEY2 >> 16)
		v ^= (a & 0xffff) ^ (KEY2 & 0xffff)
		h, l = v >> 8, v & 255
		out[i] ^= h
		out[i + 1] ^= l
		out[i + 2] ^= h
		out[i + 3] ^= l

	return bytes(out)

def read_archive(path):
	# Read the first program SIMM. Allow a common enclosing folder.
	with zipfile.ZipFile(path) as z:
		entries = {}
		for info in z.infolist():
			if info.is_dir():
				continue
			name = PurePosixPath(info.filename.replace('\\', '/')).name
			if name in entries:
				raise ValueError('Oops. Duplicate ROM filenames. Use a single complete SIMM set')

			entries[name] = info

		names = [f'jojoba-simm1.{i}' for i in range(4)]
		if any(n not in entries or entries[n].file_size != 0x200000 for n in names):
			raise ValueError('Oops. Expected four 2mb jojoba-simm files (1.0-1.3)')

		lanes = [z.read(entries[n]) for n in names]

	if tuple(sha(l[:BASE // 4]) for l in lanes) not in (PREFIX_SHA, CLONE_PREFIX_SHA):
		raise ValueError('Oops. Unsupported game revision: first SIMM prefix does not match the verified ROM')
	encrypted = bytearray(BANK_SIZE - BASE)
	for i, l in enumerate(lanes):
		encrypted[i::4] = l[BASE // 4:]

	return entries, lanes, crypt(encrypted)

def check_sequence(data, trim_padding=False):
	s = Sequence(data)
	used = 33

	for track in s.pointers:
		notes, trace = s.timeline(track)
		if not trace or (trace[-1][1].raw[0] not in (0xff, 0xce, 0xd4, 0xd5, 0xd6, 0xd7)):
			raise ValueError(f'Oops. Track {track}: missing supported end/loop command')
		if any(not 0 <= n.pitch <= 127 for n in notes):
			raise ValueError(f'Oops. Track {track}: out-of-range pitch')

		used = max(used, *(e.offset + len(e.raw) for _, e in trace))

	if trim_padding:
		# ROM slots may end in zero padding, especially after an earlier export.
		# Preserve final zero-valued command operands and only trim if the native
		# safety validator confirms the shorter sequence is still valid.
		used = max(used, len(bytes(data).rstrip(b'\x00')))
		if used < len(data) and not validate(data[:used]).errors:
			s = Sequence(data[:used])

	return s


# ----------------------------------------------------
# Patch data
# ----------------------------------------------------
@dataclass(frozen=True)
class Patch:
	song: int
	old_address: int
	new_address: int
	capacity: int
	size: int
	mode: str
	plain: bytes


# ----------------------------------------------------
# ROM reader and export
# ----------------------------------------------------
class Rom:
	def __init__(self, path):
		self.path = Path(path).resolve()
		self.entries, self.lanes, self.plain = read_archive(self.path)
		self.is_fightcade = tuple(sha(l[:BASE // 4]) for l in self.lanes) == CLONE_PREFIX_SHA
		self.is_clean_clone = self.is_fightcade and tuple(sha(lane) for lane in self.lanes) == CLEAN_CLONE_SHA

		# fightcade exact bios file
		if self.is_fightcade and 'jojoba_japan_nocd.29f400.u2' not in self.entries:
			raise ValueError('Oops. FightCade clone BIOS is missing. Select a working jojobanr1.zip')
		table = self.plain[8:8 + COUNT * 4]
		self.relocated_song = None
		original_table = table

		if sha(table) != TABLE_SHA:
			# only recognize the single relocation
			if not self.is_fightcade:
				raise ValueError('Oops. Unsupported sequence table.')
			self.check_donor()
			values = [v for (v,) in struct.iter_unpack('>I', table)]
			moved = [i for i, v in enumerate(values) if v and BASE + v >= FREE_START]
			if len(moved) != 1 or moved[0] not in MUSIC_IDS or moved[0] == 0 or values[moved[0]] != FREE_START - BASE:
				raise ValueError('Oops. Unsupported relocated sequence table.')

			song = moved[0]
			before = max(v for v in values[:song] if v)
			after = next(v for v in values[song + 1:] if v)
			if not TABLE + COUNT * 4 + 1 - BASE <= before < after <= 0x7A48B3 - BASE:
				raise ValueError('Oops. Invalid relocation neighbors.')

			prefix, suffix = table[:4 * song], table[4 * (song + 1):]
			prefix_hash = hashlib.sha256(prefix)

			for address in range(before + 1, after):
				h = prefix_hash.copy()
				h.update(struct.pack('>I', address))
				h.update(suffix)
				if h.hexdigest() == TABLE_SHA:
					original_table = prefix + struct.pack('>I', address) + suffix
					break
			else:
				raise ValueError('Oops. Relocated sequence table does not match the original ROM.')

			self.relocated_song = song

		self.pointers = {i: BASE + v for i, (v,) in enumerate(struct.iter_unpack('>I', original_table)) if v}
		addresses = list(self.pointers.values())
		if addresses != sorted(set(addresses)) or addresses[0] != TABLE + COUNT * 4 + 1 or addresses[-1] != 0x7A48B3:
			raise ValueError('Oops. Unexpected sequence table layout')

		self.ends = dict(zip(self.pointers, addresses[1:] + [0x7A48E2]))
		if self.relocated_song is not None:
			song = self.relocated_song
			# reserve at most the native 16-bit sequence size.
			self.pointers[song] = FREE_START
			self.ends[song] = min(FREE_START + 65535, FREE_END)
			if any(self.plain[self.ends[song] - BASE:FREE_END - BASE]):
				raise ValueError('Oops. Unexpected data outside the relocated sequence.')

			self.relocated_bytes = self.read_relocated_sequence()

	def read_relocated_sequence(self):
		song = self.relocated_song
		block = self.plain[self.pointers[song] - BASE:self.ends[song] - BASE]

		# strip zero padding, but retain any zero-valued final command operand.
		seq = Sequence(block)
		used = max([len(block.rstrip(b'\x00'))] + [e.offset + len(e.raw)
					for t in seq.pointers for _, e in seq.timeline(t)[1]])
		data = block[:used]
		validate(data).require()
		return data

	def song_bytes(self, song):
		if song not in self.pointers:
			raise ValueError(f'Oops. No native sequence for ID {song}')
		if song == self.relocated_song:
			return self.relocated_bytes

		return self.plain[self.pointers[song] - BASE:self.ends[song] - BASE]

	def label(self, song):
		return f'{song:02d} - {NAMES.get(song, "Theme / jingle " + str(song))}'

	def plan(self, song, data, reloc_ok=False):
		# Prepare, but do not write experimental relocated patch.
		data = bytes(data)
		validate(data).require()
		if song not in MUSIC_IDS:
			raise ValueError('Oops. Only indexed music themes may be replaced. Sound effects are protected')

		self.check_donor()
		old = self.pointers.get(song)
		if old is None:
			raise ValueError(f'Oops. No native sequence for ID {song}')

		capacity = self.ends[song] - old
		new = old
		mode = 'in-place'
		plain = bytearray(self.plain)

		if len(data) > capacity:
			if not reloc_ok:
				raise ValueError(f'Oops. Edited sequence is {len(data):,} bytes. Original slot is {capacity:,}. Experimental relocation required.')
			if not self.is_fightcade or tuple(sha(lane) for lane in self.lanes) != CLEAN_CLONE_SHA:
				raise ValueError('Oops. Experimental relocation requires a clean FightCade ROM')
			if song == 0:
				raise ValueError('Oops. Relocating sequence 0 is disabled because its pointer defines the sequence table length. Not ideal.')
			if len(data) > FREE_END - FREE_START:
				raise ValueError('Oops. Sequence is larger than the candidate free region')
			if any(plain[FREE_START - BASE:FREE_END - BASE]):
				raise ValueError('Oops. Overwrite restricted. Candidate relocation region is not entirely zero-filled.')

			new = FREE_START
			mode = 'experimental relocation'
			struct.pack_into('>I', plain, TABLE - BASE + 4 * song, new - BASE)

		plain[new - BASE:new - BASE + len(data)] = data
		# clear stale bytes only inside this song's original slot, never a neighbor
		if new == old and len(data) < capacity:
			plain[old - BASE + len(data):self.ends[song] - BASE] = bytes(capacity - len(data))
		assert len(plain) == len(self.plain)
		return Patch(song, old, new, capacity, len(data), mode, bytes(plain))

	# export only the verified clone profile.
	def check_donor(self):
		if not self.is_fightcade:
			raise ValueError('Oops. Export requires the FightCade jojobanr1 ROM')
		if tuple(crc32(lane) for lane in self.lanes) != CLONE_CRCS:
			raise ValueError('Oops. Donor program CRCs do not match the original clone')

		for name, expected in CLONE_OTHER.items():
			info = self.entries.get(name)
			if info is None or (info.CRC, info.file_size) != expected:
				raise ValueError(f'Oops. Donor member {name} is missing or has an unexpected checksum/size')

	# check the permitted edit regions independently of the patch builder
	def verify_diff(self, patch, plain, corrected=False):
		if patch.song not in MUSIC_IDS or patch.song not in self.pointers:
			raise ValueError('Oops. Invalid music destination')
		old = self.pointers[patch.song]
		capacity = self.ends[patch.song] - old
		if (patch.old_address, patch.capacity) != (old, capacity):
			raise ValueError('Oops. Patch metadata does not match the donor')
		if not 33 <= patch.size <= 65535 or len(plain) != len(self.plain):
			raise ValueError('Oops. Invalid program or sequence length')

		new = patch.new_address
		if patch.mode == 'in-place':
			if new != old or patch.size > capacity:
				raise ValueError('Oops. In-place patch exceeds its original slot')
			regions = [(old, self.ends[patch.song])]
			if any(plain[new - BASE + patch.size:self.ends[patch.song] - BASE]):
				raise ValueError('Oops. Unexpected nonzero bytes in the unused portion of the slot')
		elif patch.mode == 'experimental relocation':
			if patch.song == 0 or new != FREE_START or patch.size <= capacity or new + patch.size > FREE_END:
				raise ValueError('Oops. Invalid experimental relocation bounds')
			if tuple(sha(lane) for lane in self.lanes) != CLEAN_CLONE_SHA:
				raise ValueError('Oops. Relocation is restricted to the exact original ROM')
			if any(self.plain[FREE_START - BASE:FREE_END - BASE]):
				raise ValueError('Oops. Relocation candidate region is not empty')

			pointer = TABLE + 4 * patch.song
			regions = [(pointer, pointer + 4), (new, new + patch.size)]
		else:
			raise ValueError('Oops. Unknown export mode')

		if struct.unpack_from('>I', plain, TABLE - BASE + 4 * patch.song)[0] + BASE != new:
			raise ValueError('Oops. Exported song pointer differs')
		if corrected:
			regions.append((CRC_START, CRC_END))
		last = BASE

		for a, b in sorted(regions):
			if a < last or b > BANK_SIZE:
				raise ValueError('Oops. Overlapping or out-of-range authorized write regions')
			if plain[last - BASE:a - BASE] != self.plain[last - BASE:a - BASE]:
				raise ValueError(f'Oops. Unexpected program difference outside authorized range 0x{last:X}-0x{a:X}')

			last = b

		if plain[last - BASE:] != self.plain[last - BASE:]:
			raise ValueError('Oops. Unexpected program difference after authorized ranges')
		if plain[new - BASE:new - BASE + patch.size] != patch.plain[new - BASE:new - BASE + patch.size]:
			raise ValueError('Oops. Exported sequence differs from the planned native sequence')

		if not corrected:
			validate(plain[new - BASE:new - BASE + patch.size]).require()

	def write(self, patch, output):
		# Write a temporary ZIP and verify the decrypted data.
		output = Path(output).resolve()
		if not output.parent.is_dir():
			raise ValueError('Oops. Output folder does not exist')
		if not output.suffix.lower() == '.zip':
			raise ValueError('Oops. Choose a .zip output file')
		if self.is_fightcade and tuple(crc32(l) for l in self.lanes) != CLONE_CRCS:
			raise ValueError('Oops. Chosen ROM CRCs differ from original jojobanr1. Reload the original ROM')

		self.check_donor()
		self.verify_diff(patch, patch.plain)
		encrypted = crypt(patch.plain)
		updates = {f'jojoba-simm1.{i}': self.lanes[i][:BASE // 4] + encrypted[i::4] for i in range(4)}

		# fix CRC in each changed SIMM lane. use zero padding or a verified old correction only.
		expected_data = bytearray(patch.plain)
		for i in range(4):
			name = f'jojoba-simm1.{i}'
			target = self.entries[name].CRC
			if crc32(updates[name]) == target:
				continue
			if patch.plain[CRC_START - BASE:CRC_END - BASE] != self.plain[CRC_START - BASE:CRC_END - BASE]:
				raise ValueError('Oops. CRC correction region overlaps edited program data')

			if any(self.plain[CRC_START - BASE + i:CRC_END - BASE:4]):
				# re-export only if clone CRC matches and padding outside the CRC fix is zero
				if not self.is_fightcade or target != CLONE_CRCS[i]:
					raise ValueError('Oops. CRC correction region is not verified zero padding')
				padding_start = (self.ends[self.relocated_song]
								if self.relocated_song is not None else FREE_START)
				if any(self.plain[padding_start - BASE:CRC_START - BASE]) or any(self.plain[CRC_END - BASE:0x7FFFE0 - BASE]):
					raise ValueError('Oops. CRC correction region is not isolated padding')

			before = updates[name]
			after = fix_crc32(before, target, CRC_OFFSET)
			updates[name] = after
			for j in range(4):
				pos = CRC_START - BASE + 4 * j + i
				expected_data[pos] ^= before[CRC_OFFSET + j] ^ after[CRC_OFFSET + j]

		fd, tmp = tempfile.mkstemp(prefix='.hftf-', suffix='.zip', dir=output.parent)
		os.close(fd)

		try:
			with zipfile.ZipFile(self.path) as source, zipfile.ZipFile(
				tmp,
				'w',
				compression=zipfile.ZIP_DEFLATED,
				compresslevel=3,
			) as dest:
				for name, info in self.entries.items():
					contents = updates[name] if name in updates else source.read(info)
					dest.writestr(copy(info) if self.is_fightcade else name, contents)

			entries, lanes, plain = read_archive(tmp)
			self.verify_diff(patch, plain, corrected=True)

			# SHA-256 for untouched files. compare changed lanes to ZIP readback
			with zipfile.ZipFile(self.path) as source, zipfile.ZipFile(tmp) as dest:
				if dest.testzip() is not None:
					raise ValueError('Oops. Output ZIP integrity test failed')
				for name, info in self.entries.items():
					original = source.read(info)
					actual = dest.read(entries[name])
					expected = updates.get(name, original)
					if sha(actual) != sha(expected):
						raise ValueError(f'Oops. Output member SHA-256 differs: {name}')

					if name in updates:
						lane = int(name[-1])
						if original != self.lanes[lane] or actual[:BASE // 4] != original[:BASE // 4]:
							raise ValueError('Oops. Donor changed during export or program prefix differs')

			if plain != expected_data:
				raise ValueError('Oops. Output verification failed: reconstructed program differs')
			if entries.keys() != self.entries.keys():
				raise ValueError('Oops. Output verification failed: archive member list differs')

			for name, info in self.entries.items():
				if (entries[name].CRC, entries[name].file_size) != (info.CRC, info.file_size):
					raise ValueError(f'Oops. Output verification failed: {name} differs')
			if struct.unpack_from('>I', plain, TABLE - BASE + 4 * patch.song)[0] + BASE != patch.new_address:
				raise ValueError('Oops. Output verification failed: song pointer differs')

			os.replace(tmp, output)
		finally:
			if os.path.exists(tmp):
				os.unlink(tmp)

		return output

# command line tools
def main():
	p = argparse.ArgumentParser(description=__doc__)
	p.add_argument('rom', type=Path, help='Clean jojobanr1.zip ROM')
	sub = p.add_subparsers(dest='action', required=True)
	sub.add_parser('list')

	e = sub.add_parser('extract')
	e.add_argument('song', type=int)
	e.add_argument('output', type=Path)

	w = sub.add_parser('patch')
	w.add_argument('song', type=int)
	w.add_argument('sequence', type=Path)
	w.add_argument('output', type=Path)

	w.add_argument(
		'--relocate',
		action='store_true',
		help='Allow experimental relocation into safe unused ROM space',
	)

	# parse arguments and load the ROM
	a = p.parse_args()
	r = Rom(a.rom)

	if a.action == 'list':
		for song in MUSIC_IDS:
			print(f'{r.label(song):35} {r.pointers[song]:08X}  {len(r.song_bytes(song)):5} bytes')

	elif a.action == 'extract':
		with a.output.open('wb') as f:
			f.write(r.song_bytes(a.song))

	# plan and apply the ROM patch
	else:
		patch = r.plan(a.song, a.sequence.read_bytes(), a.relocate)
		out = r.write(patch, a.output)

		print(f'{patch.mode}: song {a.song}, {patch.size} bytes at 0x{patch.new_address:06X}. Output: {out}')
		print('Test offline first.')
if __name__ == '__main__':
	main()