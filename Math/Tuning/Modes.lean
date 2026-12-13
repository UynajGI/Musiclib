import Math.Tuning.Comparison
import Math.Rhythm.MetricalPeriods
import Math.Transformational.Messiaen
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Musiclib.Math.Tuning.Modes
open Scale Rhythm Rhythm.Vuza Finset Function

variable {n k : ℕ}

@[ext] structure Rooted (n : ℕ) where
  notes : Finset (ZMod n)
  tonic : ZMod n
  mem : tonic ∈ notes

def rotate (s : Cyclic k n) (i : ℕ) : Rooted n := ⟨slots s, s.pitch i, slots_mem s i⟩

def transpose (a : Rooted n) (t : ZMod n) : Rooted n :=
  ⟨a.notes.image (· + t), a.tonic + t, mem_image_of_mem _ a.mem⟩

def invert (a : Rooted n) (c : ZMod n) : Rooted n :=
  ⟨a.notes.image (c - ·), c - a.tonic, mem_image_of_mem _ a.mem⟩

def normal (A : Finset (ZMod n)) (r : ZMod n) := A.image (· - r)

theorem mem_normal (A : Finset (ZMod n)) (r x : ZMod n) : x ∈ normal A r ↔ x + r ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rwa [sub_add_cancel]
  · exact fun h ↦ mem_image.mpr ⟨x + r, h, add_sub_cancel_right ..⟩

theorem transpose_iff (a b : Rooted n) :
    (∃ t, transpose a t = b) ↔ normal a.notes a.tonic = normal b.notes b.tonic := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [normal, transpose, image_image, comp_def]
    exact image_congr fun x _ ↦ by abel
  · intro h
    refine ⟨b.tonic - a.tonic, ?_⟩
    apply Rooted.ext
    · change a.notes.image (· + (b.tonic - a.tonic)) = b.notes
      calc
        _ = (normal a.notes a.tonic).image (· + b.tonic) := by
          rw [normal, image_image, comp_def]
          exact image_congr fun x _ ↦ by abel
        _ = _ := by rw [h]; simp [normal, image_image, comp_def]
    · change a.tonic + (b.tonic - a.tonic) = b.tonic
      abel

theorem transpose_equivalence : Equivalence (fun a b : Rooted n ↦ ∃ t, transpose a t = b) := by
  simp_rw [transpose_iff]
  exact ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

theorem normal_eq (A : Finset (ZMod n)) (r u : ZMod n) :
    normal A r = normal A u ↔ r - u ∈ periods A := by
  constructor
  · intro e x
    have h : x - u ∈ normal A r ↔ x - u ∈ normal A u := by rw [e]
    rw [mem_normal, mem_normal, sub_add_cancel, show x - u + r = x + (r - u) by abel] at h
    exact h
  · intro h
    ext x
    rw [mem_normal, mem_normal]
    simpa only [show x + u + (r - u) = x + r by abel] using h (x + u)

def mode (s : Cyclic k n) (i : ℕ) := normal (slots s) (s.pitch i)

theorem rotate_iff (s : Cyclic k n) (i j : ℕ) :
    (∃ t, transpose (rotate s i) t = rotate s j) ↔ mode s i = mode s j :=
  transpose_iff _ _

theorem mode_spans (s : Cyclic k n) (i : ℕ) :
    mode s i = (range k).image (fun r ↦ (span s i r : ZMod n)) := by
  let u : Cyclic k n := {
    positive := s.positive
    pitch := fun r ↦ s.pitch (i + r)
    increasing := fun _ _ h ↦ s.increasing (Nat.add_lt_add_left h i)
    period := fun r ↦ by rw [← Nat.add_assoc, s.period] }
  have eq : slots u = slots s := by
    refine eq_of_subset_of_card_le ?_ (by rw [slots_card, slots_card])
    intro x hx
    obtain ⟨r, _, rfl⟩ := mem_image.mp hx
    exact slots_mem s (i + r)
  rw [mode, ← eq, normal, slots, image_image]
  simp only [u, span, Int.cast_sub, comp_def]

private theorem rank_le (s z : Cyclic k n) (i j r : ℕ) (hr : r < k) (h : mode s i = mode z j)
    (ih : ∀ u < r, span s i u = span z j u) : span s i r ≤ span z j r := by
  rw [mode_spans, mode_spans] at h
  have mem : (span z j r : ZMod n) ∈ (range k).image (fun t ↦ (span s i t : ZMod n)) := by
    rw [h]
    exact mem_image.mpr ⟨r, mem_range.mpr hr, rfl⟩
  obtain ⟨u, hu, he⟩ := mem_image.mp mem
  have ub := mem_range.mp hu
  obtain ⟨l₁, h₁⟩ := span_range s i u ub.le
  obtain ⟨l₂, h₂⟩ := span_range z j r hr.le
  have eq : span s i u = span z j r := by
    have d := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp he
    rcases lt_trichotomy (span s i u) (span z j r) with lt | e | gt
    · have := Int.le_of_dvd (sub_pos.mpr lt) d
      omega
    · exact e
    · have dn : (n : ℤ) ∣ span s i u - span z j r := by
        rw [← neg_sub]
        exact dvd_neg.mpr d
      have := Int.le_of_dvd (sub_pos.mpr gt) dn
      omega
  rcases lt_or_ge u r with lt | ge
  · rw [ih u lt] at eq
    have := z.increasing (Nat.add_lt_add_left lt j)
    unfold span at eq
    omega
  · rw [← eq]
    exact sub_le_sub (s.increasing.monotone (Nat.add_le_add_left ge i)) le_rfl

theorem mode_eq_between (s z : Cyclic k n) (i j : ℕ) :
    mode s i = mode z j ↔ span s i = span z j := by
  constructor
  · intro h
    have initial (r : ℕ) (hr : r < k) : span s i r = span z j r := by
      induction r using Nat.strong_induction_on with
      | h r ih =>
        exact le_antisymm (rank_le s z i j r hr h (fun u hu ↦ ih u hu (hu.trans hr)))
          (rank_le z s j i r hr h.symm (fun u hu ↦ (ih u hu (hu.trans hr)).symm))
    have per : Periodic (fun r ↦ span s i r - span z j r) k := by
      intro r
      simp only [span, ← Nat.add_assoc, s.period, z.period]
      abel
    funext r
    have e := per.map_mod_nat r
    rw [initial _ (Nat.mod_lt _ s.positive), sub_self] at e
    exact sub_eq_zero.mp e.symm
  · intro h
    rw [mode_spans, mode_spans, h]

theorem mode_eq (s : Cyclic k n) (i j : ℕ) : mode s i = mode s j ↔ span s i = span s j :=
  mode_eq_between s s i j

def gaps (s : Cyclic k n) (i : ℕ) := span s i 1

def shift (g : ℕ → ℤ) (i : ℕ) := g (i + 1)

theorem shift_apply (g : ℕ → ℤ) (i r : ℕ) : shift^[i] g r = g (i + r) := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', shift, ih, show i + (r + 1) = i.succ + r by omega]

theorem gap_iff (s : Cyclic k n) (i j : ℕ) :
    mode s i = mode s j ↔ shift^[i] (gaps s) = shift^[j] (gaps s) := by
  rw [mode_eq]
  have diff (a r : ℕ) : shift^[a] (gaps s) r = span s a (r + 1) - span s a r := by
    rw [shift_apply, gaps]
    simp only [span, ← Nat.add_assoc]
    abel
  constructor
  · intro h
    funext r
    rw [diff, diff, h]
  · intro h
    funext r
    induction r with
    | zero => simp [span]
    | succ r ih =>
      have e := congrFun h r
      rw [diff, diff, ih] at e
      exact sub_left_inj.mp e

theorem gap_period (s : Cyclic k n) : IsPeriodicPt shift k (gaps s) := by
  change shift^[k] (gaps s) = gaps s
  funext r
  rw [shift_apply, Nat.add_comm k r]
  simp only [gaps, span, show r + k + 1 = r + 1 + k by omega, s.period]
  abel

theorem gap_least (s : Cyclic k n) :
    IsLeast {d : ℕ | 0 < d ∧ Periodic (gaps s) d} (minimalPeriod shift (gaps s)) := by
  have per (d : ℕ) : IsPeriodicPt shift d (gaps s) ↔ Periodic (gaps s) d := by
    change shift^[d] (gaps s) = gaps s ↔ ∀ r, gaps s (r + d) = gaps s r
    simp only [funext_iff, shift_apply, Nat.add_comm d]
  exact ⟨⟨(gap_period s).minimalPeriod_pos s.positive, (per _).mp (isPeriodicPt_minimalPeriod _ _)⟩,
    fun d hd ↦ ((per d).mpr hd.2).minimalPeriod_le hd.1⟩

theorem mode_count (s : Cyclic k n) :
    ((range k).image (mode s)).card = minimalPeriod shift (gaps s) := by
  let d := minimalPeriod shift (gaps s)
  have pos : 0 < d := (gap_least s).1.1
  have bound : d ≤ k := (gap_period s).minimalPeriod_le s.positive
  have eq : (range k).image (mode s) = (range d).image (mode s) := by
    refine le_antisymm ?_ (image_subset_image (range_mono bound))
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i % d, mem_range.mpr (Nat.mod_lt _ pos),
      (gap_iff s _ _).mpr iterate_mod_minimalPeriod_eq⟩
  rw [eq, card_image_of_injOn, card_range]
  intro i hi j hj e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi) (mem_range.mp hj)).mp
    ((gap_iff s i j).mp e)

theorem count_mul (A X : Finset (ZMod n)) (h : periods A ≤ periods X) :
    (X.image (normal A)).card * Nat.card (periods A) = X.card := by
  have fiber (B : Finset (ZMod n)) (hB : B ∈ X.image (normal A)) :
      (X.filter (fun x ↦ normal A x = B)).card = Nat.card (periods A) := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hB
    let e : (X.filter (fun x ↦ normal A x = normal A r)) ≃ periods A := {
      toFun := fun x ↦ ⟨x.val - r, (normal_eq A x.val r).mp (mem_filter.mp x.property).2⟩
      invFun := fun t ↦ ⟨r + t.val, mem_filter.mpr ⟨(h t.property r).mpr hr,
        (normal_eq A _ r).mpr (by rw [add_sub_cancel_left]; exact t.property)⟩⟩
      left_inv := fun x ↦ Subtype.ext (show r + (x.val - r) = x.val by abel)
      right_inv := fun t ↦ Subtype.ext (add_sub_cancel_left r t.val) }
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_congr e
  have maps : Set.MapsTo (normal A) (X : Set (ZMod n)) (X.image (normal A)) :=
    fun _ hx ↦ mem_image_of_mem _ hx
  calc
    _ = ∑ _B ∈ X.image (normal A), Nat.card (periods A) := by rw [sum_const, smul_eq_mul]
    _ = _ := (sum_congr rfl fun B hB ↦ (fiber B hB).symm).trans
      (card_eq_sum_card_fiberwise maps).symm

theorem stabilizer_count (s : Cyclic k n) :
    Nat.card (periods (slots s)) = k / minimalPeriod shift (gaps s) := by
  have eq : (slots s).image (normal (slots s)) = (range k).image (mode s) := by
    rw [slots, image_image]
    rfl
  have mul := count_mul (slots s) (slots s) le_rfl
  rw [eq, mode_count, slots_card] at mul
  exact (Nat.div_eq_of_eq_mul_left (gap_least s).1.1 (mul_comm .. |>.trans mul).symm).symm

theorem limited_iff [NeZero n] (A : Finset (ZMod n)) :
    (univ.image (normal A)).card < n ↔ ∃ t ∈ periods A, t ≠ 0 := by
  have card : (univ : Finset (ZMod n)).card = n := by simp
  have bound := card_image_le (s := univ) (f := normal A)
  have test : (univ.image (normal A)).card < n ↔
      (univ.image (normal A)).card < (univ : Finset (ZMod n)).card := by rw [card]
  rw [test, lt_iff_le_and_ne, and_iff_right bound, Ne, card_image_iff]
  constructor
  · intro h
    by_contra! no
    apply h
    intro x _ y _ e
    exact sub_eq_zero.mp (no _ ((normal_eq A x y).mp e))
  · rintro ⟨t, ht, ne⟩ inj
    exact ne (inj (mem_univ t) (mem_univ 0) ((normal_eq A t 0).mpr (by rwa [sub_zero])))

def omitted : Cyclic 4 12 where
  positive := by decide
  pitch i := (i : ℤ) + 4 * ((i : ℤ) / 2)
  increasing := by intro i j h; dsimp only; omega
  period := by intro i; omega

open Musiclib.Transformational.Messiaen in
theorem omitted_example :
    slots omitted = notes 195 ∧ minimalPeriod shift (gaps omitted) = 2 ∧
    (∀ t : ZMod 12, t ∈ periods (slots omitted) ↔ t = 0 ∨ t = 6) ∧
    (univ.image (normal (slots omitted))).card < 12 ∧ Limited 195 ∧
    ∀ i, ¬ SameOrbit (historical i) 195 := by
  have p : ∀ t : ZMod 12, t ∈ periods (slots omitted) ↔ t = 0 ∨ t = 6 := by
    change ∀ t : ZMod 12, (∀ x, x + t ∈ slots omitted ↔ x ∈ slots omitted) ↔ t = 0 ∨ t = 6
    decide +kernel
  rw [← mode_count]
  exact ⟨by rw [omitted_mode.1]; decide +kernel, by decide +kernel, p,
    (limited_iff _).mpr ⟨6, (p 6).mpr (Or.inr rfl), by decide⟩, omitted_mode.2⟩

theorem mode_examples :
    (({0, 2, 4, 6, 8, 10} : Finset (ZMod 12)).image
      (normal {0, 2, 4, 6, 8, 10})).card = 1 ∧
    (({0, 1, 3, 4, 6, 7, 9, 10} : Finset (ZMod 12)).image
      (normal {0, 1, 3, 4, 6, 7, 9, 10})).card = 2 ∧
    (({0, 2, 4, 5, 7, 9, 11} : Finset (ZMod 12)).image
      (normal {0, 2, 4, 5, 7, 9, 11})).card = 7 := by decide +kernel

theorem inversion_distinct :
    let a : Rooted 12 := ⟨{0, 4, 7}, 0, by decide⟩
    ¬ ∃ t, transpose a t = invert a 0 := by
  dsimp only
  rw [transpose_iff]
  decide +kernel

end Musiclib.Math.Tuning.Modes
