import Syntax.Analysis.SpanPreference
import Mathlib.Data.List.Lex

namespace Musiclib.Syntax.Analysis.GTTM.PreferenceOrder
open Musiclib.Core SpanPreference

abbrev Cue (m : Meter) (g : Group) := Reading m g → ℕ

variable {m : Meter} {g : Group} {α : Type} [LinearOrder α]

def maxima (score : Reading m g → α) (rs : List (Reading m g)) :=
  rs.filter fun r ↦ decide (∀ s ∈ rs, score s ≤ score r)

theorem maxima_iff (score : Reading m g → α) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ maxima score rs ↔ r ∈ rs ∧ ∀ s ∈ rs, score s ≤ score r := by
  simp [maxima]

def select (cs : List (Cue m g)) (rs : List (Reading m g)) :=
  cs.foldl (fun pool c ↦ maxima c pool) rs

def profile (cs : List (Cue m g)) (r : Reading m g) := cs.map (fun c ↦ c r)

private theorem lex_cons {a b : ℕ} {u v : List ℕ} :
    a :: u ≤ b :: v ↔ a ≤ b ∧ (b = a → u ≤ v) := by
  rw [← not_lt, List.cons_lt_cons_iff, not_or, not_lt, not_and, not_lt]

theorem select_eq_lex (cs : List (Cue m g)) (rs : List (Reading m g)) :
    select cs rs = maxima (profile cs) rs := by
  induction cs generalizing rs with
  | nil =>
    change rs = maxima (profile []) rs
    symm
    apply List.filter_eq_self.mpr
    intro r _
    exact decide_eq_true fun _ _ ↦ le_rfl
  | cons c cs ih =>
    change select cs (maxima c rs) = _
    rw [ih]
    unfold maxima
    rw [List.filter_filter]
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change (∀ s ∈ maxima c rs, profile cs s ≤ profile cs r) ∧ (∀ s ∈ rs, c s ≤ c r) ↔
      ∀ s ∈ rs, c s :: profile cs s ≤ c r :: profile cs r
    simp only [lex_cons]
    constructor
    · rintro ⟨tail, top⟩ s hs
      refine ⟨top s hs, fun eq ↦ tail s ((maxima_iff _ _ _).mpr ⟨hs, ?_⟩)⟩
      rw [← eq]
      exact top
    intro h
    refine ⟨?_, fun s hs ↦ (h s hs).1⟩
    intro s hs
    obtain ⟨mem, best⟩ := (maxima_iff _ _ _).mp hs
    exact (h s mem).2 (le_antisymm (best r hr) (h s mem).1)

theorem select_iff (cs : List (Cue m g)) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ select cs rs ↔ r ∈ rs ∧ ∀ s ∈ rs, profile cs s ≤ profile cs r := by
  rw [select_eq_lex, maxima_iff]

theorem select_nonempty (cs : List (Cue m g)) (rs : List (Reading m g)) :
    select cs rs ≠ [] ↔ rs ≠ [] := by
  classical
  constructor
  · rintro h rfl
    rw [select_eq_lex] at h
    exact h rfl
  intro h
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs h
  obtain ⟨s, hs, top⟩ := rs.toFinset.exists_max_image (profile cs) ⟨r, List.mem_toFinset.mpr hr⟩
  exact List.ne_nil_of_mem ((select_iff cs rs s).mpr
    ⟨List.mem_toFinset.mp hs, fun t ht ↦ top t (List.mem_toFinset.mpr ht)⟩)

theorem select_eq_tied {cs : List (Cue m g)} {rs : List (Reading m g)} {r : Reading m g}
    (h : r ∈ select cs rs) :
    select cs rs = rs.filter (fun s ↦ decide (profile cs s = profile cs r)) := by
  obtain ⟨hr, top⟩ := (select_iff _ _ _).mp h
  rw [select_eq_lex]
  apply List.filter_congr
  intro s hs
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun best ↦ le_antisymm (top s hs) (best r hr), fun eq ↦ eq.symm ▸ top⟩

theorem tied_iff {cs : List (Cue m g)} {rs : List (Reading m g)} {r s : Reading m g}
    (hr : r ∈ select cs rs) (hs : s ∈ rs) :
    s ∈ select cs rs ↔ ∀ c ∈ cs, c s = c r := by
  rw [select_eq_tied hr, List.mem_filter, decide_eq_true_eq, and_iff_right hs]
  exact List.map_eq_map_iff

theorem reorder_iff {cs ds : List (Cue m g)} (same : ∀ c, c ∈ cs ↔ c ∈ ds)
    {rs : List (Reading m g)} (hne : rs ≠ []) :
    select cs rs = select ds rs ↔ ∃ r ∈ select cs rs, r ∈ select ds rs := by
  constructor
  · intro eq
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ ((select_nonempty cs rs).mpr hne)
    exact ⟨r, hr, eq ▸ hr⟩
  rintro ⟨r, hc, hd⟩
  rw [select_eq_tied hc, select_eq_tied hd]
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, profile, List.map_eq_map_iff, same]

def stability (stable : Tree → ℕ) : Cue m g := fun r ↦ stable r.prolong

def cadence (cadential : Attack → Bool) : Cue m g := fun r ↦ (cadential r.head).toNat

theorem maxima_six (stable : Tree → ℕ) (rs : List (Reading m g)) :
    maxima (stability stable) rs = TSRPR6 stable rs := rfl

theorem maxima_seven (cadential : Attack → Bool) (rs : List (Reading m g)) :
    maxima (cadence cadential) rs = TSRPR7 cadential rs := by
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold cadence
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  cases cadential s.head <;> cases cadential r.head <;> decide

theorem six_seven (stable : Tree → ℕ) (cadential : Attack → Bool) (rs : List (Reading m g)) :
    select [stability stable, cadence cadential] rs = TSRPR7 cadential (TSRPR6 stable rs) := by
  change maxima (cadence cadential) (maxima (stability stable) rs) = _
  rw [maxima_seven, maxima_six]

theorem seven_six (stable : Tree → ℕ) (cadential : Attack → Bool) (rs : List (Reading m g)) :
    select [cadence cadential, stability stable] rs = TSRPR6 stable (TSRPR7 cadential rs) := by
  change maxima (stability stable) (maxima (cadence cadential) rs) = _
  rw [maxima_six, maxima_seven]

theorem compatible_iff (stable : Tree → ℕ) (cadential : Attack → Bool)
    {rs : List (Reading m g)} (hne : rs ≠ []) :
    select [stability stable, cadence cadential] rs =
      select [cadence cadential, stability stable] rs ↔ Shared stable cadential rs := by
  rw [reorder_iff (by intro c; simp [or_comm]) hne, six_seven, seven_six]
  constructor
  · rintro ⟨r, h, k⟩
    exact ⟨r, ((seven_iff _ _ _).mp h).1, ((six_iff _ _ _).mp k).1⟩
  intro h
  have i := intersection h
  obtain ⟨r, hr, kr⟩ := h
  exact ⟨r, (i r).1.mpr ⟨hr, kr⟩, (i r).2.mpr ⟨hr, kr⟩⟩

namespace Example
open SpanPreference.Example

theorem conflict :
    let rs := [openingHead, closingHead]
    let a := select [stability sumStability, cadence finalEvent] rs
    let b := select [cadence finalEvent, stability sumStability] rs
    a = [openingHead] ∧ b = [closingHead] ∧ a ≠ b := by
  refine ⟨rfl, rfl, fun eq ↦ ?_⟩
  exact (show [4] ≠ [2] by decide) (congrArg (List.map (stability sumStability)) eq)

theorem compatible :
    let rs := [openingHead, closingHead, alternative]
    select [stability sumStability, cadence finalEvent] rs = [alternative] ∧
    select [cadence finalEvent, stability sumStability] rs = [alternative] := by
  exact ⟨rfl, rfl⟩

end Example
end Musiclib.Syntax.Analysis.GTTM.PreferenceOrder
