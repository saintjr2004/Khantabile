# Khantabile

Khantabile is a DAW-style music editor for JoJo's Bizarre Adventure: Heritage for the Future. It lets you edit the game's music, save/import raw CPS-3 sequences and export them to a ROM.

It works in both offline and online matches and, in my testing, has been verified to have no risk of desyncing or similar issues.

## Installation (Windows)

1. Install [Python](https://www.python.org/downloads/windows/) 3.10 or newer. Keep the Python launcher (`py`) enabled during installation.
2. Download [FluidSynth](https://github.com/FluidSynth/fluidsynth/releases) and extract it to `C:\FluidSynth`. Make sure its DLLs are in `C:\FluidSynth\bin`. This plug-in is to allow for proper music preview. If FluidSynth is installed elsewhere, set the `HFTF_FLUIDSYNTH_DIR` environment variable to its `bin` folder.
3. **Ensure that the Python architecture and FluidSynth architecture are identical.** If you installed 64-bit Python, you should install 64-bit FluidSynth.
4. Install the numpy and pyfluidsynth packages by opening the Command Prompt and run these two commands:

	```bat
 	py -m pip install numpy
	py -m pip install pyfluidsynth
	```
You can also directly install these two packages from the [Python Package Index](https://pypi.org/).

5. Extract Khantabile and run `khantabile.bat`.
6. When prompted, select your own `jojobanr1.zip` ROM and an HFTF SoundFont. (Obtaining an HFTF SoundFont is covered in the next section)

## Getting the HFTF SoundFont

1. Download [VGMTrans v1.3](https://github.com/vgmtrans/vgmtrans/releases/tag/v1.3) and extract it.
2. Open your own complete `jojoban.zip` in VGMTrans. If you do not have `jojoban.zip`, rename your `jojoba.zip` to `jojoban.zip` and it will work fine. Do not use the smaller `jojobanr1.zip` clone for this step, as it lacks the required sample data.
3. Once the music is detected, right-click any song in the Collections panel and select **Save as MIDI / SF2**.
4. Export the SoundFont.
5. In Khantabile, go to **File > Load Soundfont** and open the SoundFont you extracted.

You only need to do this once, all future instances will automatically open the chosen HFTF SoundFont.

## Navigating The Editor

- Select a theme and track using the dropdowns. To start from scratch, use **Edit > Clear Song**.
- Press **N** to switch between Selection Mode and Edit Mode. Click empty space in Edit Mode to add notes using the selected Note Type.
- Drag notes to move them. Drag the right edge of a selected note to resize all selected notes, clamped to the space before each next note. The left edge adjusts an individual note.
- Note Type sets the snap grid and default new note length. Thin subdivisions follow the chosen snap when zoomed in, with thicker lines every four beats. Edit Mode shows a snapped note preview and dragging shows a snap guide.
- Use the Instrument dropdown to edit the current instrument assignment. Move the playhead and use **Song Structure > Add Instrument Change** to add a native instrument command in the current bank. Double-click an orange instrument label to edit that exact command. Changes in repeated native patterns affect every instance.
- Use Velocity, Pitch and Vibrato below the piano roll to edit individual notes. 
- Drag tracks to reorder them. Right-click to insert or remove a track. The strip shows the native channel count out of **16**. Inactive notes are gray by default, or disable **Edit > Gray Ghost Notes** to restore track colors.
- Double-click a velocity point to set its exact volume. Shift-click or Shift-drag to select multiple notes or points. Right-click a selected note or real controller point to remove the whole selection. Shared native controller points may also be removed from repeated occurrences.
- Click on a point in a note line in the Pitch/Vibrato menus to add a pitch bend/vibrato point, and click to drag it up and down to change amplitude.
- Pan, Volume (Master or Secondary), Tremolo and Portamento lanes edit track-wide controller points. Click to add, drag to change values, Shift-drag to select multiple points and right-click a point to delete it. Values carry forward until the next native command, including through rests. Native repeated patterns can share points.
- **Song Structure > Add Tempo Change** inserts or edits a tempo at the playhead on the existing tempo track. Double-click green BPM text to edit its native command. Edit Tempo still scales the whole song.
- **Show Mixer** controls track volume, mute, solo and the preview metronome. **Show Events** lists native commands and instrument IDs. Right-click in Events to edit a value, insert at the playhead, remove a command, move it to the playhead, or seek to it. The Show For Track picker determines the target track. Double-click an editable command to edit its value.
- Supported native commands: C1 tempo, C2 bank (0 only), C3 pitch, C4 instrument, C5 vibrato depth, C6 master volume, C7 pan, C8 secondary volume, C9 portamento, DD relative transpose, E0 LFO reset, E1 LFO rate, E2 tremolo and E7 fine tune. Changes are undoable and checked by the native sequence validator. Repeated native patterns may share a single command. Insertion and removal are blocked where safe relocation cannot be verified. Loop, jump, end and unknown commands remain protected from raw edits. Use Song Structure to manage loops and track length.
- Tremolo uses the same LFO rate and reset commands as vibrato. Portamento is editable as a raw native byte but is not auditioned yet.
- **Song Structure** lets you change the tempo, song length and loop range, or insert, remove and duplicate sections of music.

Copying includes pitch bend, vibrato depth/rate, volume, pan, portamento, tremolo and fine tuning within each selected note. The destination track retains its instrument, bank, tempo and transpose. Destination controller values are restored outside the pasted notes.

Use **Edit > Copy Notes Only** to omit effects. LFO phase resets and structural commands are not copied. Native overlap and time limits are still in play.

### Shortcuts

| Key | Action |
| --- | --- |
| Space | Play / Stop |
| Shift+Space | Pause in place |
| N | Toggle editing mode |
| Shift+Click / Drag | Add to selection |
| Ctrl+A | Select current track |
| Ctrl+C | Copy notes with effects |
| Ctrl+X | Remove selected notes without changing the clipboard |
| Ctrl+V | Paste at playhead |
| Ctrl+Z / Y | Undo / Redo |
| Ctrl+S | Export ROM |
| Ctrl+L | Load ROM |
| Arrow keys | Move selected notes |
| Ctrl+Mouse Wheel | Zoom |
| Shift+Mouse Wheel | Move selected notes one tick earlier/later |
| Ctrl+Alt+Mouse Wheel | Change selected note velocity by one (0–63) |
| Ctrl+Up / Down | Transpose selection by one octave |
| Left Click | Pan in Selection Mode, Add new notes in Edit Mode. |
| Middle / Right Mouse Drag | Pan |

## Importing MIDI

1. Select the theme you want to replace (or import without a ROM to create a standalone sequence).
2. Choose **File > Import MIDI...** and open a standard `.mid` or `.midi` file.
3. Choose how to handle a polyphonic MIDI:
	- **Split chords into separate tracks** (default): assigns overlapping notes to separate monophonic CPS-3 channels.
	- **Require monophonic MIDI**: refuses overlapping notes within an included part.
	- **Simplify to one voice per part**: keeps the highest note of a chord and shortens earlier notes that overlap later notes. Not recommended as this may change the arrangement.
4. Review the mapping table. MIDI tracks are separated by channel and General MIDI program (and by drum key on channel 10). Double-click a part to choose a native HFTF instrument, adjust its volume and note velocity percentages, transpose it by semitones, or skip it. Select multiple parts to skip or include them in bulk.
5. Optionally save or load the mapping JSON for a MIDI with the same track/channel/program layout. Enable **Loop entire song** if you want an infinite native loop from tick 0.
6. Click **Import**, review the conversion notices, and confirm. The imported notes and controller events appear in the normal editor. If replacing an existing song, Ctrl+Z restores the previous arrangement. The loaded ROM/theme remains the same until you export.

Standard MIDI formats 0 and 1 with PPQN timing are supported. Format 2, SMPTE timing and malformed files are not.

## Saving and Exporting

Use **File > Save Sequence** to save your work as a `.seq` file. To edit it again, select a target theme and use **File > Load Sequence**.

There are six example sequences supplied in the installation for you to import as a reference.

To use your music in-game:

1. Check the Sequence Capacity and use **Edit > Validate Song** to check for issues.
2. Use **Song Structure > Synchronize Loops** only if you actually want the tracks to share a common loop.
3. Select **File > Export ROM** and review the checks.
4. Save the modified ROM as `jojobanr1.zip`, and then load that from your emulator of choice. Keep a clean copy of your original ROM just in case.
5. Test it offline before using it online.

## Credits

References I used for the sound engines, formatting, MIDI importing, and ROM editing:
[VGMTrans](https://github.com/vgmtrans/vgmtrans), [MAME](https://github.com/mamedev/mame), [TigerS-Midi-to-CPS3](https://github.com/Babro2410/TigerS-Midi-to-CPS3), and [CPS3-VST](https://github.com/gibletto/cps3-vst). Relevant licenses are included. Thanks!

Don't ask me for where to get the ROMs. You can look it up :)
