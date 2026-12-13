import Syntax.Traditions.Modal

namespace Musiclib.Syntax.Traditions.Turkish

open Musiclib.Core Musiclib.Global.Maqam Modal

abbrev Melody := Phrase .comma

def rast : List ℤ := ([9, 8, 5, 9, 9, 8, 5] : List ℤ).scanl (· + ·) 0
def acemli : List ℤ := ([9, 8, 5, 9, 9, 4, 9] : List ℤ).scanl (· + ·) 0

theorem rast_pitches :
    rast = [0, 9, 17, 22, 31, 40, 48, 53] ∧ acemli = [0, 9, 17, 22, 31, 40, 44, 53] ∧
    (17 : PC .comma) ∉ rast53.scale := by decide +kernel

theorem microtonal_third (semitones : ℤ) : 12 * (17 : ℤ) ≠ 53 * semitones := by omega

def rises (start stop anchor : ℤ) (p : Melody) : Bool :=
  let xs := heights p
  timed p && xs.all (fun k ↦ decide (k ∈ rast)) &&
    decide (xs.head? = some start ∧ xs.getLast? = some stop ∧ anchor ∈ xs ∧
      xs.Pairwise (· < ·))

def returns (p : Melody) : Bool :=
  let xs := heights p
  timed p && decide (xs.head? = some 53 ∧ xs.getLast? = some 0 ∧ xs.Pairwise (· > ·)) &&
    ((xs.all (fun k ↦ decide (k ∈ rast)) && decide (48 ∈ xs)) ||
     (xs.all (fun k ↦ decide (k ∈ acemli)) && decide (44 ∈ xs)))

def seyir (tonic : ℤ) (lower upper descent : Melody) : Bool :=
  rises 0 31 17 (relative tonic lower) && rises 31 53 48 (relative tonic upper) &&
    returns (relative tonic descent)

theorem seyir_shift (tonic d : ℤ) (a b c : Melody) :
    seyir (tonic + d) (shift d a) (shift d b) (shift d c) = seyir tonic a b c := by
  simp [seyir]

theorem neva_junction {tonic : ℤ} {a b c : Melody} (h : seyir tonic a b c = true) :
    (heights (relative tonic a)).getLast? = some 31 ∧
    (heights (relative tonic b)).head? = some 31 := by
  simp only [seyir, rises, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2.2.1, h.1.2.2.1⟩

theorem opening_separation {tonic : ℤ} {a b c : Melody} (h : seyir tonic a b c = true) :
    17 ∈ heights (relative tonic a) ∧
      ¬ ∀ x ∈ heights (relative tonic a), (x : PC .comma) ∈ rast53.scale := by
  simp only [seyir, rises, Bool.and_eq_true, decide_eq_true_eq] at h
  have h17 : 17 ∈ heights (relative tonic a) := h.1.1.2.2.2.1
  exact ⟨h17, fun hin ↦ rast_pitches.2.2 (by simpa using hin 17 h17)⟩

theorem mapped_opening {tonic : ℤ} {a b c : Melody} (h : seyir tonic a b c = true)
    (f : ℤ → PC .comma) (ok : ∀ x ∈ heights (relative tonic a), f x ∈ rast53.scale) :
    f 17 ≠ 17 := by
  intro eq
  exact rast_pitches.2.2 (eq ▸ ok 17 (opening_separation h).1)

structure DrumKeys where
  dum : SpelledPitch
  tek : SpelledPitch
  ka : SpelledPitch
  distinct : dum ≠ tek ∧ tek ≠ ka ∧ dum ≠ ka

def sofyan (k : DrumKeys) : List Event := [.note k.dum 2, .note k.tek 1, .note k.ka 1]

def cycles (k : DrumKeys) : ℕ → List Event
  | 0 => []
  | n + 1 => sofyan k ++ cycles k n

theorem cycles_elapsed (k : DrumKeys) (n : ℕ) :
    Voice.elapsed (cycles k n) = (n : Duration) * 4 := by
  have bar : Voice.elapsed (sofyan k) = 4 := by
    simp only [Voice.elapsed, sofyan, List.map_cons, List.map_nil, Event.duration,
      List.sum_cons, List.sum_nil]
    decide +kernel
  induction n with
  | zero => simp [cycles, Voice.elapsed]
  | succ n ih => rw [cycles, Voice.elapsed_append, bar, ih, Nat.cast_succ, add_mul, one_mul,
      add_comm]

def accompanied (k : DrumKeys) (n : ℕ) (v : Voice) (p : Melody) : Bool :=
  timed p && decide (0 < n ∧ v.events = cycles k n ∧
    (p.map Note.duration).sum = (n : Duration) * 4)

theorem synchronized {k : DrumKeys} {n : ℕ} {v : Voice} {p : Melody}
    (h : accompanied k n v p = true) : Voice.elapsed v.events = (p.map Note.duration).sum := by
  simp only [accompanied, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2.2.1, cycles_elapsed, h.2.2.2]

private def lowerPhrase : Melody := [⟨0, 1⟩, ⟨9, 1⟩, ⟨17, 1⟩, ⟨31, 1⟩]
private def second : Melody := [⟨31, 1⟩, ⟨40, 1⟩, ⟨48, 1⟩, ⟨53, 1⟩]
private def last : Melody := [⟨53, 1⟩, ⟨44, 1⟩, ⟨31, 1⟩, ⟨0, 1⟩]
private def keys : DrumKeys := ⟨⟨.C, 0, 3⟩, ⟨.D, 0, 3⟩, ⟨.E, 0, 3⟩, by decide⟩

theorem seyir_examples :
    seyir 0 lowerPhrase second last = true ∧
    seyir 0 [⟨0, 1⟩, ⟨9, 1⟩, ⟨16, 1⟩, ⟨31, 1⟩] second last = false ∧
    seyir 0 lowerPhrase [⟨31, 1⟩, ⟨40, 1⟩, ⟨44, 1⟩, ⟨53, 1⟩] last = false := by
  decide +kernel

theorem sofyan_examples :
    accompanied keys 3 ⟨cycles keys 3⟩ (lowerPhrase ++ second ++ last) = true ∧
    accompanied keys 1 ⟨[.note keys.dum 1, .note keys.tek 2, .note keys.ka 1]⟩ lowerPhrase = false ∧
    accompanied keys 1 ⟨[.note keys.dum 2, .note keys.ka 1, .note keys.tek 1]⟩ lowerPhrase =
      false := by
  decide +kernel

end Musiclib.Syntax.Traditions.Turkish
