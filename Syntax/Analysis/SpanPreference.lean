import Syntax.Analysis.RuleCriteria
import Syntax.Analysis.Alap

namespace Musiclib.Syntax.Analysis.GTTM.SpanPreference
open Musiclib.Core Musiclib.Syntax.Global.Raga

structure Reading (m : Meter) (g : Group) where
  time : Tree
  prolong : Tree
  timed : TimeSpan m g time
  projected : Prolongation g prolong

variable {m : Meter} {g : Group}

def Reading.head (r : Reading m g) := r.time.head

theorem in_group (r : Reading m g) : r.head ∈ g.events := by
  rw [← r.timed.1]
  exact r.time.head_mem_surface

def TSRPR6 (stable : Tree → ℕ) (rs : List (Reading m g)) :=
  rs.filter fun r ↦ decide (∀ s ∈ rs, stable s.prolong ≤ stable r.prolong)

theorem six_iff (stable : Tree → ℕ) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ TSRPR6 stable rs ↔ r ∈ rs ∧ ¬ ∃ s ∈ rs, stable r.prolong < stable s.prolong := by
  simp [TSRPR6]

theorem head_iff (stable : Tree → ℕ) (rs : List (Reading m g)) (a : Attack) :
    a ∈ (TSRPR6 stable rs).map Reading.head ↔
      ∃ r ∈ rs, r.head = a ∧ ∀ s ∈ rs, stable s.prolong ≤ stable r.prolong := by
  simp only [List.mem_map, six_iff, not_exists, not_and, not_lt]
  exact ⟨fun ⟨r, ⟨h, le⟩, eq⟩ ↦ ⟨r, h, eq, le⟩,
    fun ⟨r, h, eq, le⟩ ↦ ⟨r, ⟨h, le⟩, eq⟩⟩

theorem six_nonempty (stable : Tree → ℕ) (rs : List (Reading m g)) :
    TSRPR6 stable rs ≠ [] ↔ rs ≠ [] := by
  classical
  constructor
  · rintro h rfl
    exact h rfl
  intro h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rs h
  obtain ⟨y, hy, best⟩ := rs.toFinset.exists_max_image (fun a ↦ stable a.prolong)
    ⟨x, List.mem_toFinset.mpr hx⟩
  apply List.ne_nil_of_mem (a := y)
  rw [six_iff]
  refine ⟨List.mem_toFinset.mp hy, ?_⟩
  rintro ⟨s, hs, gt⟩
  exact gt.not_ge (best s (List.mem_toFinset.mpr hs))

def TSRPR7 (cadential : Attack → Bool) (rs : List (Reading m g)) :=
  rs.filter fun r ↦ decide (∀ s ∈ rs, cadential s.head = true → cadential r.head = true)

theorem seven_iff (cadential : Attack → Bool) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ TSRPR7 cadential rs ↔ r ∈ rs ∧
      ((∃ s ∈ rs, cadential s.head = true) → cadential r.head = true) := by
  simp [TSRPR7]

theorem seven_present {cadential : Attack → Bool} {rs : List (Reading m g)}
    (h : ∃ s ∈ rs, cadential s.head = true) :
    TSRPR7 cadential rs = rs.filter (fun r ↦ cadential r.head) := by
  unfold TSRPR7
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  obtain ⟨s, hs, ok⟩ := h
  exact ⟨fun f ↦ f s hs ok, fun a _ _ _ ↦ a⟩

theorem seven_absent {cadential : Attack → Bool} {rs : List (Reading m g)}
    (h : ¬ ∃ s ∈ rs, cadential s.head = true) : TSRPR7 cadential rs = rs := by
  apply List.filter_eq_self.mpr
  intro r _
  apply decide_eq_true
  exact fun s hs ok ↦ False.elim (h ⟨s, hs, ok⟩)

theorem seven_nonempty (cadential : Attack → Bool) (rs : List (Reading m g)) :
    TSRPR7 cadential rs ≠ [] ↔ rs ≠ [] := by
  by_cases h : ∃ s ∈ rs, cadential s.head = true
  · obtain ⟨s, hs, ok⟩ := h
    exact iff_of_true (List.ne_nil_of_mem ((seven_iff cadential rs s).mpr ⟨hs, fun _ ↦ ok⟩))
      (List.ne_nil_of_mem hs)
  · rw [seven_absent h]

abbrev Figure (pattern : List Degree → Bool) (endpoints : Finset (ℕ × ℕ)) (stop : Duration)
    (xs : List Alap.Tone) :=
  2 ≤ xs.length ∧ xs.Pairwise (fun x y ↦ x.voice = y.voice ∧ x.onset < y.onset) ∧
    pattern (xs.map Alap.Tone.degree) = true ∧ ∃ z, xs.getLast? = some z ∧ z.onset < stop ∧
      stop ≤ z.onset + z.held ∧ (z.voice, z.index) ∈ endpoints

theorem closes_iff (pattern : List Degree → Bool) (endpoints : Finset (ℕ × ℕ))
    (stop : Duration) (xs : List Alap.Tone) :
    Alap.closes pattern endpoints stop xs = true ↔ Figure pattern endpoints stop xs := by
  constructor
  · intro h
    obtain ⟨len, pat, z⟩ := Alap.final_tone h
    simp only [Alap.closes, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨len, h.1.1.2, pat, z⟩
  · rintro ⟨len, ord, pat, z, hz, a, b, c⟩
    simp [Alap.closes, len, ord, pat, hz, a, b, c]

def marked (pattern : List Degree → Bool) (endpoints : Finset (ℕ × ℕ)) (stop : Duration)
    (figures : Attack → List (List Alap.Tone)) (a : Attack) :=
  (figures a).any (Alap.closes pattern endpoints stop)

theorem marked_iff (pattern : List Degree → Bool) (endpoints : Finset (ℕ × ℕ)) (stop : Duration)
    (figures : Attack → List (List Alap.Tone)) (a : Attack) :
    marked pattern endpoints stop figures a = true ↔
      ∃ xs ∈ figures a, Figure pattern endpoints stop xs := by
  simp only [marked, List.any_eq_true, closes_iff]

abbrev Shared (stable : Tree → ℕ) (cadential : Attack → Bool) (rs : List (Reading m g)) :=
  ∃ r ∈ TSRPR6 stable rs, r ∈ TSRPR7 cadential rs

theorem shared_iff (stable : Tree → ℕ) (cadential : Attack → Bool)
    {rs : List (Reading m g)} (hne : rs ≠ []) :
    Shared stable cadential rs ↔ ((∃ s ∈ rs, cadential s.head = true) →
      ∃ r ∈ TSRPR6 stable rs, cadential r.head = true) := by
  constructor
  · rintro ⟨r, h, k⟩ hit
    exact ⟨r, h, ((seven_iff _ _ _).mp k).2 hit⟩
  intro h
  by_cases hit : ∃ s ∈ rs, cadential s.head = true
  · obtain ⟨r, hr, ok⟩ := h hit
    exact ⟨r, hr, (seven_iff _ _ _).mpr ⟨((six_iff _ _ _).mp hr).1, fun _ ↦ ok⟩⟩
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ ((six_nonempty stable rs).mpr hne)
  exact ⟨r, hr, by rw [seven_absent hit]; exact ((six_iff _ _ _).mp hr).1⟩

theorem intersection {stable : Tree → ℕ} {cadential : Attack → Bool}
    {rs : List (Reading m g)} (h : Shared stable cadential rs) (r : Reading m g) :
    (r ∈ TSRPR7 cadential (TSRPR6 stable rs) ↔
      r ∈ TSRPR6 stable rs ∧ r ∈ TSRPR7 cadential rs) ∧
    (r ∈ TSRPR6 stable (TSRPR7 cadential rs) ↔
      r ∈ TSRPR6 stable rs ∧ r ∈ TSRPR7 cadential rs) := by
  obtain ⟨s, s6, s7⟩ := h
  rw [seven_iff, six_iff stable (TSRPR7 cadential rs)]
  constructor
  · constructor
    · rintro ⟨r6, ok⟩
      refine ⟨r6, (seven_iff _ _ _).mpr ⟨((six_iff _ _ _).mp r6).1, ?_⟩⟩
      exact fun hit ↦ ok ⟨s, s6, ((seven_iff _ _ _).mp s7).2 hit⟩
    · rintro ⟨r6, r7⟩
      refine ⟨r6, ?_⟩
      rintro ⟨t, t6, hit⟩
      exact ((seven_iff _ _ _).mp r7).2 ⟨t, ((six_iff _ _ _).mp t6).1, hit⟩
  constructor
  · rintro ⟨r7, best⟩
    have le : stable s.prolong ≤ stable r.prolong := le_of_not_gt fun gt ↦ best ⟨s, s7, gt⟩
    refine ⟨(six_iff _ _ _).mpr ⟨((seven_iff _ _ _).mp r7).1, ?_⟩, r7⟩
    rintro ⟨t, ht, gt⟩
    exact ((six_iff _ _ _).mp s6).2 ⟨t, ht, le.trans_lt gt⟩
  · rintro ⟨r6, r7⟩
    refine ⟨r7, ?_⟩
    rintro ⟨t, t7, gt⟩
    exact ((six_iff _ _ _).mp r6).2 ⟨t, ((seven_iff _ _ _).mp t7).1, gt⟩

theorem order_iff (stable : Tree → ℕ) (cadential : Attack → Bool)
    {rs : List (Reading m g)} (hne : rs ≠ []) :
    (∀ r, r ∈ TSRPR7 cadential (TSRPR6 stable rs) ↔
      r ∈ TSRPR6 stable (TSRPR7 cadential rs)) ↔ Shared stable cadential rs := by
  constructor
  · intro same
    obtain ⟨r, h⟩ := List.exists_mem_of_ne_nil _
      ((seven_nonempty cadential _).mpr ((six_nonempty stable _).mpr hne))
    exact ⟨r, ((seven_iff _ _ _).mp h).1, ((six_iff _ _ _).mp ((same r).mp h)).1⟩
  exact fun h r ↦ (intersection h r).1.trans (intersection h r).2.symm

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example

def openingHead : Reading commonTime phrase :=
  ⟨firstRoot, firstRoot, attachment_conflict.1, attachment_conflict.2.1⟩

def closingHead : Reading commonTime phrase :=
  ⟨timeTree, prolongTree, full_analysis.2.1, full_analysis.2.2⟩

def alternative : Reading commonTime phrase :=
  ⟨timeTree, firstRoot, full_analysis.2.1, attachment_conflict.2.1⟩

def sumStability (p : Tree) := ((branches p).map Branch.stability).sum

def finalEvent (a : Attack) := decide (a = closing)

theorem conflict :
    let rs := [openingHead, closingHead]
    sumStability openingHead.prolong = 4 ∧ sumStability closingHead.prolong = 2 ∧
    (TSRPR6 sumStability rs).map Reading.head = [opening] ∧
    (TSRPR7 finalEvent rs).map Reading.head = [closing] ∧
    (TSRPR7 finalEvent (TSRPR6 sumStability rs)).map Reading.head = [opening] ∧
    (TSRPR6 sumStability (TSRPR7 finalEvent rs)).map Reading.head = [closing] := by
  decide +kernel

theorem tied :
    let rs := [openingHead, closingHead, alternative]
    closingHead.head = alternative.head ∧
    (TSRPR6 sumStability rs).map Reading.head = [opening, closing] ∧
    (TSRPR7 finalEvent rs).map Reading.head = [closing, closing] ∧
    (TSRPR7 finalEvent (TSRPR6 sumStability rs)).map Reading.head = [closing] ∧
    (TSRPR6 sumStability (TSRPR7 finalEvent rs)).map Reading.head = [closing] := by
  decide +kernel

theorem harmonic_tie :
    TSRPR6b (fun _ ↦ 0) openingHead.time ∧ TSRPR6b (fun _ ↦ 0) closingHead.time ∧
    sumStability closingHead.prolong < sumStability openingHead.prolong := by
  decide +kernel

def figures (a : Attack) : List (List Alap.Tone) :=
  if a = closing then [[⟨0, 0, 0, 3, 3, 20⟩, ⟨0, 1, 3, 2, 1, 22⟩]] else []

theorem duration_boundary :
    let rs := [openingHead, closingHead]
    let ends := fun es t ↦ marked (fun xs ↦ xs == [20, 22]) es t figures
    (TSRPR7 (ends {(0, 1)} 5) rs).map Reading.head = [closing] ∧
    (TSRPR7 (ends {(0, 1)} 6) rs).map Reading.head = [opening, closing] ∧
    (TSRPR7 (ends ∅ 5) rs).map Reading.head = [opening, closing] := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM.SpanPreference
