import Syntax.Traditions.Pulse

namespace Musiclib.Syntax.Traditions.Accompaniment

open Musiclib.Core Musiclib.Math.Rhythm Pulse

def pitches (v : Voice) : List ℤ :=
  v.events.filterMap fun e ↦ match e with
    | .note p _ => some p.chromatic
    | .rest _ => none

def below (low high : Voice) : Bool :=
  (pitches low).all fun x ↦ (pitches high).all fun y ↦ decide (x < y)

def beat : Pattern 16 := Pulse.even 16 4
def primeira : Pattern 16 := {4, 12}
def segunda : Pattern 16 := {0, 8}
def batida : Pattern 16 := {0, 3, 6, 10, 13}

theorem surdo_partition : primeira ∪ segunda = beat ∧ primeira ∩ segunda = ∅ := by
  decide +kernel

theorem batida_phase : batida = rotate 10 (Euclidean.rhythm 16 5) := by
  rw [← even_eq_rhythm]
  decide +kernel

theorem batida_syncopation : batida ∩ beat = {0} ∧ (batida \ beat).card = 4 := by
  decide +kernel

def plays (p : Pattern 16) (v : Voice) : Bool := fits (NNRat.divNat 1 4) p v

def samba (low high : Voice) : Bool :=
  plays primeira low && plays segunda high && below low high

def accompaniment (upper : Pattern 16) (bass : Voice) (chords : Score) : Bool :=
  plays beat bass && decide (2 ≤ chords.voices.length) && chords.voices.all (plays upper) &&
    decide ((bass :: chords.voices).Pairwise (fun a b ↦ below a b = true))

def bossaNova (bass : Voice) (chords : Score) : Bool := accompaniment batida bass chords

def tangoMarcato (bass : Voice) (chords : Score) : Bool := accompaniment beat bass chords

theorem all_parts_aligned {p : Pattern 16} {bass v : Voice} {chords : Score}
    (h : accompaniment p bass chords = true) (hv : v ∈ chords.voices) :
    Voice.elapsed v.events = Voice.elapsed bass.events := by
  simp only [accompaniment, plays, Bool.and_eq_true, List.all_eq_true] at h
  exact Pulse.synchronized (h.1.2 v hv) h.1.1.1

theorem marcato_attacks {bass v : Voice} {chords : Score}
    (h : tangoMarcato bass chords = true) (hv : v ∈ chords.voices) :
    attacks 0 v.events = attacks 0 bass.events := by
  simp only [tangoMarcato, accompaniment, plays, Bool.and_eq_true, List.all_eq_true] at h
  exact ((fits_iff ..).mp (h.1.2 v hv)).2.2.2.trans ((fits_iff ..).mp h.1.1.1).2.2.2.symm

private def lowDrum : Voice := ⟨[.rest 1, .note ⟨.C, 0, 2⟩ 2, .note ⟨.C, 0, 2⟩ 1]⟩
private def highDrum : Voice := ⟨[.note ⟨.G, 0, 2⟩ 2, .note ⟨.G, 0, 2⟩ 2]⟩

theorem samba_examples :
    samba lowDrum highDrum = true ∧ samba highDrum lowDrum = false ∧
    samba lowDrum ⟨[.note ⟨.G, 0, 1⟩ 2, .note ⟨.G, 0, 1⟩ 2]⟩ = false := by
  decide +kernel

private def bassLine : Voice :=
  ⟨[.note ⟨.C, 0, 3⟩ 1, .note ⟨.G, 0, 2⟩ 1, .note ⟨.C, 0, 3⟩ 1, .note ⟨.G, 0, 2⟩ 1]⟩

private def offbeats (p : SpelledPitch) : Voice :=
  let d := NNRat.divNat 3 4
  ⟨[.note p d, .note p d, .note p 1, .note p d, .note p d]⟩

private def quarters (p : SpelledPitch) : Voice := ⟨[.note p 1, .note p 1, .note p 1, .note p 1]⟩

private def syncopated : Score := ⟨[offbeats ⟨.E, 0, 4⟩, offbeats ⟨.B, 0, 4⟩]⟩
private def marked : Score := ⟨[quarters ⟨.E, 0, 4⟩, quarters ⟨.G, 0, 4⟩]⟩

theorem bossa_examples :
    bossaNova bassLine syncopated = true ∧ bossaNova bassLine marked = false := by
  decide +kernel

theorem tango_examples :
    tangoMarcato bassLine marked = true ∧ tangoMarcato bassLine syncopated = false ∧
    tangoMarcato bassLine ⟨[quarters ⟨.E, 0, 4⟩]⟩ = false := by
  decide +kernel

end Musiclib.Syntax.Traditions.Accompaniment
