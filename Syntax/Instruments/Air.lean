import Syntax.Instruments.Breath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Musiclib.Syntax.Instruments.Breath
open Musiclib.Core

namespace Air

variable {A : Type}

def segments (amount : A → ℚ) (allowed : A → Bool) : ℚ → List A → List ℚ
  | used, [] => [used]
  | used, a :: xs => if allowed a then used :: segments amount allowed (amount a) xs
    else segments amount allowed (used + amount a) xs

abbrev Bounded (cap : ℚ) (xs : List ℚ) := ∀ x ∈ xs, x ≤ cap

def Supplied (cap : ℚ) (amount : A → ℚ) (take : A → Bool) : ℚ → List A → Prop
  | _, [] => True
  | r, a :: xs =>
    let air := if take a then cap else r
    amount a ≤ air ∧ Supplied cap amount take (air - amount a) xs

abbrev Permitted (take allowed : A → Bool) (xs : List A) :=
  ∀ a ∈ xs, take a = true → allowed a = true

theorem segments_iff (cap : ℚ) (amount : A → ℚ) (take : A → Bool) (used : ℚ) (xs : List A)
    (hn : ∀ a ∈ xs, 0 ≤ amount a) :
    Bounded cap (segments amount take used xs) ↔
      used ≤ cap ∧ Supplied cap amount take (cap - used) xs := by
  induction xs generalizing used with
  | nil => simp [segments, Bounded, Supplied]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp hn
    have tail_iff (u : ℚ) := ih u ht
    rw [segments, Supplied]
    cases h : take a
    · simp only [Bool.false_eq_true, ↓reduceIte, tail_iff, ← sub_sub]
      have he : used + amount a ≤ cap ↔ used ≤ cap ∧ amount a ≤ cap - used := by
        constructor
        · intro hle
          constructor <;> linarith
        · rintro ⟨_, hle⟩
          linarith
      rw [he, and_assoc]
    · simp only [↓reduceIte, Bounded, List.forall_mem_cons]
      exact and_congr_right fun _ ↦ tail_iff (amount a)

theorem more_air {cap : ℚ} {amount : A → ℚ} {take allowed : A → Bool} {r s : ℚ}
    {xs : List A} (hn : ∀ a ∈ xs, 0 ≤ amount a) (ht : Permitted take allowed xs)
    (hrs : r ≤ s) (hs : s ≤ cap) (hp : Supplied cap amount take r xs) :
    Supplied cap amount allowed s xs := by
  induction xs generalizing r s with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨ha, hn'⟩ := List.forall_mem_cons.mp hn
    obtain ⟨ok, ht'⟩ := List.forall_mem_cons.mp ht
    have le : (if take a then cap else r) ≤ (if allowed a then cap else s) := by
      by_cases h : take a = true
      · simp only [h, ok h, ↓reduceIte, le_refl]
      · rw [ite_eq_right h]
        split
        · exact hrs.trans hs
        · exact hrs
    have top : (if allowed a then cap else s) ≤ cap := by
      split
      · exact le_rfl
      · exact hs
    rw [Supplied] at hp ⊢
    exact ⟨hp.1.trans le, ih hn' ht' (sub_le_sub le le_rfl) ((sub_le_self _ ha).trans top) hp.2⟩

theorem full_iff {cap : ℚ} (hc : 0 ≤ cap) (amount : A → ℚ) (allowed : A → Bool)
    (xs : List A) (hn : ∀ a ∈ xs, 0 ≤ amount a) :
    (∃ take, Permitted take allowed xs ∧ Supplied cap amount take cap xs) ↔
      Bounded cap (segments amount allowed 0 xs) := by
  rw [segments_iff _ _ _ _ _ hn, sub_zero, and_iff_right hc]
  exact ⟨fun ⟨_, ht, h⟩ ↦ more_air hn ht le_rfl le_rfl h,
    fun h ↦ ⟨allowed, fun _ _ e ↦ e, h⟩⟩

theorem negative_cost :
    Bounded 1 (segments id (fun _ ↦ false) 0 [3, -2]) ∧
      ¬ Supplied 1 id (fun _ ↦ false) 1 [3, -2] := by
  norm_num [Bounded, segments, Supplied]

end Air

open Air

def Schedule (l : Lungs) (p : AirPlan) : Duration → List Note → Prop
  | _, [] => True
  | last, n :: ns => last ≤ n.start ∧ n.start < n.stop ∧ 0 < p.rate n ∧
    (p.refill n = true → last + l.inhale ≤ n.start) ∧ Schedule l p n.stop ns

variable {l : Lungs} {p : AirPlan} {last : Duration} {ns : List Note}

theorem Schedule.nonneg (h : Schedule l p last ns) : ∀ n ∈ ns, 0 ≤ cost p n := by
  induction ns generalizing last with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨_, hd, _, _, ht⟩ := h
    exact List.forall_mem_cons.mpr
      ⟨mul_nonneg (p.rate n).2 (sub_nonneg.mpr (NNRat.coe_le_coe.mpr hd.le)), ih ht⟩

theorem Schedule.run_iff (h : Schedule l p last ns) (r : ℚ) {take : Note → Bool}
    (ht : Permitted take p.refill ns) :
    run l { p with refill := take } last r ns = true ↔
      Supplied l.capacity (cost p) take r ns := by
  induction ns generalizing last r with
  | nil => simp [run, Supplied]
  | cons n ns ih =>
    obtain ⟨ho, hd, hr, hg, hs⟩ := h
    obtain ⟨ok, ht'⟩ := List.forall_mem_cons.mp ht
    rw [step, Supplied]
    have ready : Ready l { p with refill := take } last r n ↔
        cost p n ≤ if take n then (l.capacity : ℚ) else r :=
      ⟨fun ha ↦ ha.2.2.2.2, fun ha ↦ ⟨ho, hd, hr, fun e ↦ hg (ok e), ha⟩⟩
    exact and_congr ready (ih hs _ ht')

theorem refill_iff (v : Voice) (h : Schedule l p 0 (line 0 v)) :
    (∃ take, Permitted take p.refill (line 0 v) ∧ Feasible l { p with refill := take } v) ↔
      Bounded l.capacity (segments (cost p) p.refill 0 (line 0 v)) := by
  refine Iff.trans ?_ (full_iff (cap := (l.capacity : ℚ)) l.capacity.2
    (cost p) p.refill (line 0 v) h.nonneg)
  exact exists_congr fun take ↦ and_congr_right fun ht ↦ h.run_iff (take := take) l.capacity ht

namespace Wind.Example

theorem two_segments :
    let p := air (plan true 2)
    let ns := line 0 (passage [.rest 1])
    segments (cost p) p.refill 0 ns = [2, 2] ∧
      segments (cost p) (fun _ ↦ false) 0 ns = [4] := by
  dsimp only
  decide +kernel

end Wind.Example
end Musiclib.Syntax.Instruments.Breath
