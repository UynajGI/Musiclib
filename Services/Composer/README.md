# Musiclib Composer

Python implementation is available before any Lean execution; it validates the Composer JSON envelope and uses the repository's existing score exchange modules for supported formats.

## Run

From repository root:

```sh
python Services/Composer/cli.py sample quartet-32 _out/quartet.json
python Services/Composer/cli.py verify _out/quartet.json
python Services/Composer/cli.py compose _out/quartet.json --backend rule --seed 17 --count 2 --output _out/candidates.json
python Services/Composer/cli.py certificate _out/quartet.json --output _out/certificate.json
python Services/Composer/cli.py replay _out/quartet.json _out/certificate.json
python Services/Composer/cli.py export _out/quartet.json musicxml _out/quartet.musicxml
python Services/Composer/cli.py export _out/quartet.json lilypond _out/quartet.ly
python Services/Composer/cli.py export _out/quartet.json midi _out/quartet.mid
python Services/Composer/test_composer.py
```

Use `python Services/Composer/cli.py --help` for command syntax. The four family fixtures are named `long-form`, `song`, `cross-tradition`, and `media`; `quartet-32` is the complete 32-bar/four-voice timing fixture. They are authored event fixtures, not model-generated or rendered performances. They do not carry listening evaluations.

## SDK

Add `Services/Composer` to `PYTHONPATH` and import `composer`. The public functions include `prepare`, `new_project`, `compose`, `rewrite`, `verify`, `compare`, `explain`, `certificate_bundle`, `replay_bundle`, `import_score`, `export_score`, and `migration`. Probability and LLM backends require actual configured adapters. The probability adapter must return a measured conditional probability for a candidate that passes hard constraints; no probability is synthesized by the deterministic backends.

## Certificate lifecycle

`certificate` creates a frozen input manifest bound to project/version, spec, score and final events. `replay` detects stale or cross-project packages in Python. The result explicitly remains pending remote Lean execution. The Lean command and axiom audit command are included in the manifest for the remote runner; Python replay does not claim a Lean theorem. Arbitrary Lean snippets are not accepted by the SDK.

## Export limitations

MusicXML, LilyPond and MIDI are projected through existing IO implementations. Composer IDs and provenance are intentionally absent from the exchanged score; they remain in the project and manifest. Existing IO subsets reject unsupported notation rather than silently flattening it. Current MIDI output requires `mido` and uses PPQN 480; WAV rendering also requires LilyPond, FluidSynth and a soundfont. No render or listening measurement is recorded by fixture creation.

## Verification on 218

From a clean checkout at the same commit, run the Python test command above. For actual exchange and audio checks, install `Services/IO/requirements.txt`, LilyPond, FluidSynth and TimGM6mb soundfont, then run:

```sh
python Services/Composer/cli.py sample quartet-32 _out/quartet.json
python Services/Composer/cli.py export _out/quartet.json musicxml _out/quartet.musicxml
python Services/Composer/cli.py export _out/quartet.json midi _out/quartet.mid
python Services/Composer/cli.py export _out/quartet.json lilypond _out/quartet.ly
python Services/IO/check_render.py _out/render --soundfont /usr/share/sounds/sf2/TimGM6mb.sf2
```

The existing `check_render.py` uses the legacy fixed 120 BPM assumption for its two old examples; Composer exports retain their own tempo in project metadata, but the current MIDI exporter does not encode tempo. The first example MIDI explicitly needs 625000 microseconds per quarter note (96 BPM); 128 beats at 96 BPM is 80 seconds. Until tempo-map and Composer-aware render support land, `check_render.py` is not an acceptance test for the quartet's 80-second timing. Remote verification should separately run the generated certificate manifest's Lean replay and `scripts/audit_axioms.lean` against the relevant imported modules.
