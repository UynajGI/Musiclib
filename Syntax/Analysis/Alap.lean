import Syntax.Analysis.Optimal
import Syntax.Global.Raga

namespace Musiclib.Syntax.Analysis.Alap
open Musiclib.Core Musiclib.Syntax.Global.Raga Optimal

structure Tone where
  voice : ℕ
  index : ℕ
  onset : Duration
  held : Duration
  audible : Duration
  degree : Degree
  deriving DecidableEq

abbrev Sa (x : Tone) := x.degree = 0 ∨ x.degree = 22

def candidates (v : ℕ) (xs : Finset Tone) : Finset Tone :=
  xs.filter fun x ↦ x.voice = v ∧ 0 < x.held ∧ 0 < x.audible

def apr1 (s : Finset Tone) := s.filter fun x ↦ ∀ y ∈ s, y.audible ≤ x.audible

def apr2 (s : Finset Tone) := s.filter fun x ↦ ∀ y ∈ s, Sa y → Sa x

def apr3 (rank : Degree → ℕ) (s : Finset Tone) :=
  s.filter fun x ↦ ¬Sa x → ∀ y ∈ s, ¬Sa y → rank y.degree ≤ rank x.degree

def common (rank : Degree → ℕ) (s : Finset Tone) := apr1 s ∩ apr2 s ∩ apr3 rank s

theorem longest (s : Finset Tone) : apr1 s = best s (fun x ↦ x.audible.val) := by
  ext x
  rw [apr1, Finset.mem_filter, best_iff]
  rfl

theorem has_sa {s : Finset Tone} (h : ∃ y ∈ s, Sa y) (rank : Degree → ℕ) :
    common rank s = (apr1 s).filter Sa := by
  obtain ⟨y, hy, sa⟩ := h
  ext x
  simp only [common, apr2, apr3, Finset.mem_inter, Finset.mem_filter]
  constructor
  · intro hit
    exact ⟨hit.1.1, hit.1.2.2 y hy sa⟩
  rintro ⟨hx, sx⟩
  have mem := (Finset.mem_filter.mp hx).1
  exact ⟨⟨hx, mem, fun _ _ _ ↦ sx⟩, mem, fun no ↦ (no sx).elim⟩

theorem no_sa {s : Finset Tone} (h : ∀ y ∈ s, ¬Sa y) (rank : Degree → ℕ) :
    common rank s = (apr1 s).filter fun x ↦ ∀ y ∈ s, rank y.degree ≤ rank x.degree := by
  ext x
  simp only [common, apr2, apr3, Finset.mem_inter, Finset.mem_filter]
  constructor
  · intro hit
    exact ⟨hit.1.1, fun y hy ↦ hit.2.2 (h _ hit.2.1) y hy (h _ hy)⟩
  rintro ⟨hx, top⟩
  have mem := (Finset.mem_filter.mp hx).1
  exact ⟨⟨hx, mem, fun y hy sy ↦ (h y hy sy).elim⟩, mem, fun _ y hy _ ↦ top y hy⟩

def closes (pattern : List Degree → Bool) (endpoints : Finset (ℕ × ℕ)) (stop : Duration)
    (xs : List Tone) : Bool :=
  decide (2 ≤ xs.length ∧ xs.Pairwise (fun x y ↦ x.voice = y.voice ∧ x.onset < y.onset)) &&
    pattern (xs.map Tone.degree) && xs.getLast?.any fun z ↦
      decide (z.onset < stop ∧ stop ≤ z.onset + z.held ∧ (z.voice,z.index) ∈ endpoints)

theorem final_tone {p : List Degree → Bool} {e : Finset (ℕ × ℕ)} {t : Duration}
    {xs : List Tone} (h : closes p e t xs = true) :
    2 ≤ xs.length ∧ p (xs.map Tone.degree) = true ∧
      ∃ z, xs.getLast? = some z ∧ z.onset < t ∧ t ≤ z.onset + z.held ∧ (z.voice,z.index) ∈ e := by
  simp only [closes, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, h.1.2, ?_⟩
  have last := h.2
  cases eq : xs.getLast? with
  | none => simp [eq] at last
  | some z => exact ⟨z, rfl, by simpa [eq] using last⟩

namespace Example
private def sa : Tone := ⟨0,1,3,2,1,22⟩
private def ni : Tone := ⟨0,0,0,3,3,20⟩
private def rank (i : Degree) := i.val
private def close (xs : List Degree) := xs == [20,22]

theorem conflict :
    let s := candidates 0 {ni,sa}
    let long := { sa with held := 3, audible := 3 }
    let pa := { sa with degree := (13 : Degree) }
    apr1 s = {ni} ∧ apr2 s = {sa} ∧ apr3 rank s = s ∧ common rank s = ∅ ∧
    common rank {ni,long} = {long} ∧ common rank {ni,pa} = {ni} ∧
    common (fun i ↦ 22 - i.val) {ni,pa} = ∅ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem melodic :
    closes close {(0,1)} 4 [ni,sa] = true ∧ closes close {(0,1)} 5 [ni,sa] = true ∧
    closes close {(0,1)} 6 [ni,sa] = false ∧ closes close ∅ 4 [ni,sa] = false ∧
    closes close {(0,1)} 4 [sa] = false := by decide +kernel

end Example
end Musiclib.Syntax.Analysis.Alap
