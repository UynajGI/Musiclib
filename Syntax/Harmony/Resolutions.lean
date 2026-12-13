import Syntax.Harmony.Modulation

namespace Musiclib.Syntax.Harmony.Resolutions
open Musiclib.Core

def keys (v : Voicing) : List ℤ := v.pitches.map SpelledPitch.chromatic

theorem same_keys {a : Analysis} {u v : Voicing} (h : reinterpret a u = some v) :
    keys v = keys u := by
  let f := respell? (a.kind.tones a.key)
  change (do return ⟨← f u.soprano, ← f u.alto, ← f u.tenor, ← f u.bass⟩ : Option Voicing) =
    some v at h
  cases hs : f u.soprano <;> rw [hs] at h
  · cases h
  cases ha : f u.alto <;> rw [ha] at h
  · cases h
  cases ht : f u.tenor <;> rw [ht] at h
  · cases h
  cases hb : f u.bass <;> rw [hb] at h
  · cases h
  have eq := Option.some.inj (show some _ = some v from h)
  subst v
  simp only [keys, Voicing.pitches, List.map_cons, List.map_nil, respell_preserves_pitch hs,
    respell_preserves_pitch ha, respell_preserves_pitch ht, respell_preserves_pitch hb]

structure Reading where
  label : Analysis
  notes : Voicing
  deriving DecidableEq

def possible (r : Practice) (sound : List ℤ) (next : List Analysis) (w : Voicing)
    (x : Reading) : Bool :=
  decide (keys x.notes = sound) && realization r x.label x.notes && next.any fun b ↦
    realization r b w && partWriting r x.label b x.notes w

def survivors (r : Practice) (sound : List ℤ) (next : List Analysis) (w : Voicing)
    (pool : Finset Reading) : Finset Reading := pool.filter (fun x ↦ possible r sound next w x)

variable {r : Practice} {sound : List ℤ} {next : List Analysis} {w : Voicing}
  {pool : Finset Reading} {x y : Reading}

theorem mem_survivors : x ∈ survivors r sound next w pool ↔ x ∈ pool ∧
    keys x.notes = sound ∧ realization r x.label x.notes = true ∧
    ∃ b ∈ next, realization r b w = true ∧ partWriting r x.label b x.notes w = true := by
  simp [survivors, possible, and_assoc]

theorem unique_iff : survivors r sound next w pool = {x} ↔
    x ∈ pool ∧ possible r sound next w x = true ∧
    ∀ z ∈ pool, possible r sound next w z = true → z = x := by
  constructor
  · intro h
    have hx : x ∈ survivors r sound next w pool := h.symm ▸ Finset.mem_singleton_self _
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    refine ⟨hx, hp, fun z hz hq ↦ ?_⟩
    have t : z ∈ survivors r sound next w pool := Finset.mem_filter.mpr ⟨hz, hq⟩
    rwa [h, Finset.mem_singleton] at t
  · rintro ⟨hx, hp, hu⟩
    ext z
    rw [survivors, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun a ↦ hu z a.1 a.2, by rintro rfl; exact ⟨hx, hp⟩⟩

theorem distinguishes (ne : x ≠ y) :
    (survivors r sound next w {x, y} = {x} ∨ survivors r sound next w {x, y} = {y}) ↔
      possible r sound next w x ≠ possible r sound next w y := by
  cases hx : possible r sound next w x <;> cases hy : possible r sound next w y <;>
    simp [unique_iff, hx, hy, ne, ne.symm]

theorem diminished_fifth {k : Key} {i : Inversion} {v : Voicing}
    (h : realization r ⟨k, .primary .viiDim7, i⟩ v = true) :
    v.has (offset k.tonic 10 17) = true := by
  have hc := (Bool.and_eq_true_iff.mp h).2
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have one : v.copies (offset k.tonic 6 11) ≤ 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hn).1
  by_contra hh
  have hf := Bool.eq_false_iff.mpr hh
  simp [complete, Kind.tertian?, distributed, dominantChord, hf] at hc
  omega

theorem opposite_motion {a b c d : Analysis} {v u t : Voicing} {k : Key}
    (ha : a.kind = .augmented .german) (hk : a.key = k)
    (hs : sameSpelling (offset k.tonic 3 6) v.soprano = true)
    (ht : tendencies a b v w = true)
    (hc : c.kind = .primary .V7)
    (hu : sameSpelling (offset c.key.tonic 10 17) u.soprano = true)
    (soundEq : v.soprano.chromatic = u.soprano.chromatic) (moved : u.soprano ≠ t.soprano)
    (hr : tendencies c d u t = true) : t.soprano.chromatic < w.soprano.chromatic := by
  have up := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ht ⟨v.soprano, w.soprano⟩ (by simp [movements]))).2
  change alteredResolution a ⟨v.soprano, w.soprano⟩ = true at up
  simp only [alteredResolution, ha, hk] at up
  have rise := (Bool.and_eq_true_iff.mp up).2
  simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, Motion.stepUp, Motion.delta]
    at rise
  have delta : w.soprano.chromatic - v.soprano.chromatic = 1 := (of_decide_eq_true rise.1).2
  have down := every_seventh_descends (a := c) (p := offset c.key.tonic 10 17)
    (by rw [hc]; rfl) hr (m := ⟨u.soprano, t.soprano⟩) (by simp [movements]) hu moved
  change _ ∧ -2 ≤ t.soprano.chromatic - u.soprano.chromatic ∧
    t.soprano.chromatic - u.soprano.chromatic ≤ -1 at down
  omega

namespace Example
open Harmony.Examples

def sixth : Reading := ⟨⟨cMinor, .augmented .german, .root⟩,
  ⟨⟨.F,1,4⟩, ⟨.E,-1,4⟩, ⟨.C,0,4⟩, ⟨.A,-1,3⟩⟩⟩

def seventh : Reading := ⟨dbDominant, { sixth.notes with soprano := ⟨.G,-1,4⟩ }⟩

def sixFour : Analysis := ⟨cMinor, .natural 0 .triad, .second⟩
def toG : Voicing := ⟨⟨.G,0,4⟩, ⟨.E,-1,4⟩, ⟨.C,0,4⟩, ⟨.G,0,3⟩⟩
def toDb : Voicing := ⟨⟨.F,0,4⟩, ⟨.D,-1,4⟩, ⟨.D,-1,4⟩, ⟨.D,-1,3⟩⟩

set_option maxHeartbeats 1000000 in
theorem resolution_pair :
    let sound : List ℤ := [66, 63, 60, 56]
    let next := [sixFour, dbTonic]
    keys sixth.notes = sound ∧ keys seventh.notes = sound ∧ sixth.notes ≠ seventh.notes ∧
    reinterpret seventh.label sixth.notes = some seventh.notes ∧
    survivors chorale sound next toG {sixth, seventh} = {sixth} ∧
    survivors chorale sound next toDb {sixth, seventh} = {seventh} ∧
    survivors chorale sound next sixth.notes {sixth, seventh} = ∅ ∧
    pivot chorale sixth.label dbTonic seventh.label sixth.notes toDb true = true ∧
    pivot chorale sixth.label dbTonic seventh.label sixth.notes toDb false = false := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem other_resolutions :
    let n : Reading := ⟨⟨cMinor, .neapolitan, .first⟩,
      ⟨⟨.F,0,4⟩, ⟨.D,-1,4⟩, ⟨.A,-1,3⟩, ⟨.F,0,2⟩⟩⟩
    let d : Reading := ⟨⟨cMinor, .primary .viiDim7, .root⟩,
      ⟨⟨.A,-1,4⟩, ⟨.F,0,4⟩, ⟨.D,0,4⟩, ⟨.B,0,3⟩⟩⟩
    let v : Voicing := ⟨⟨.D,0,4⟩, ⟨.B,0,3⟩, ⟨.G,0,3⟩, ⟨.G,0,2⟩⟩
    let i : Voicing := ⟨⟨.G,0,4⟩, ⟨.E,-1,4⟩, ⟨.C,0,4⟩, ⟨.C,0,4⟩⟩
    let next : List Analysis := [⟨cMinor, .primary .V, .root⟩, ⟨cMinor, .natural 0 .triad, .root⟩]
    possible chorale (keys n.notes) next v n = true ∧
    possible chorale (keys n.notes) next i n = false ∧
    possible chorale (keys d.notes) next i d = true ∧
    realization chorale { n.label with inversion := .root } n.notes = false ∧
    realization chorale d.label { d.notes with alto := ⟨.B,0,3⟩ } = false := by
  decide +kernel

end Example
end Musiclib.Syntax.Harmony.Resolutions
