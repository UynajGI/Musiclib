import Math.Meter.Layers
import Mathlib.Data.Nat.Factorization.Basic

namespace Musiclib.Meter

abbrev Joint (xs : List Grid) (t : ℤ) := ∀ g ∈ xs, g.Hit t

def cycleLength : List Grid → ℕ
  | [] => 1
  | g :: gs => Nat.lcm g.period (cycleLength gs)

theorem cycle_pos (xs : List Grid) : 0 < cycleLength xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons g gs ih => exact Nat.lcm_pos g.positive ih

private theorem lcm_dvd_int (a b : ℕ) (t : ℤ) :
    (Nat.lcm a b : ℤ) ∣ t ↔ (a : ℤ) ∣ t ∧ (b : ℤ) ∣ t := by
  rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
  exact ⟨fun h ↦ ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩,
    fun h ↦ Nat.lcm_dvd h.1 h.2⟩

private theorem gcd_distributes {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  have hab := Nat.gcd_pos_of_pos_left b ha
  have hac := Nat.gcd_pos_of_pos_left c ha
  apply Nat.factorization_inj (show Nat.gcd a (Nat.lcm b c) ≠ 0 from
    (Nat.gcd_pos_of_pos_left _ ha).ne') (show Nat.lcm _ _ ≠ 0 from (Nat.lcm_pos hab hac).ne')
  rw [Nat.factorization_gcd ha.ne' (Nat.lcm_pos hb hc).ne',
    Nat.factorization_lcm hb.ne' hc.ne', Nat.factorization_lcm hab.ne' hac.ne',
    Nat.factorization_gcd ha.ne' hb.ne', Nat.factorization_gcd ha.ne' hc.ne']
  ext p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left (a.factorization p) (b.factorization p) (c.factorization p)

theorem joint_solutions {xs : List Grid} {u : ℤ} (hu : Joint xs u) (t : ℤ) :
    Joint xs t ↔ (cycleLength xs : ℤ) ∣ t - u := by
  induction xs with
  | nil => simp [Joint, cycleLength]
  | cons g gs ih =>
    rw [Joint, List.forall_mem_cons] at hu ⊢
    rw [cycleLength, lcm_dvd_int, ← ih hu.2]
    apply and_congr_left
    intro _
    constructor
    · intro h
      convert dvd_sub h hu.1 using 1
      ring
    · intro h
      unfold Grid.Hit
      convert dvd_add h hu.1 using 1
      ring

private theorem compatible_cycle (g : Grid) (xs : List Grid) {t : ℤ} (ht : Joint xs t)
    (h : ∀ x ∈ xs, compatible g x = true) :
    (Nat.gcd g.period (cycleLength xs) : ℤ) ∣ t - g.phase := by
  induction xs with
  | nil => simp [cycleLength]
  | cons x xs ih =>
    rw [Joint, List.forall_mem_cons] at ht
    rw [List.forall_mem_cons] at h
    rw [cycleLength, gcd_distributes g.positive x.positive (cycle_pos xs), lcm_dvd_int]
    refine ⟨?_, ih ht.2 h.2⟩
    have dx : (Nat.gcd g.period x.period : ℤ) ∣ x.period := by
      exact_mod_cast Nat.gcd_dvd_right g.period x.period
    have dif : (Nat.gcd g.period x.period : ℤ) ∣ x.phase - g.phase := of_decide_eq_true h.1
    convert dvd_add (dx.trans ht.1) dif using 1
    ring

theorem joint_iff (xs : List Grid) :
    (∃ t, Joint xs t) ↔ ∀ g ∈ xs, ∀ x ∈ xs, compatible g x = true := by
  constructor
  · rintro ⟨t, ht⟩ g hg x hx
    exact (coincidence g x).mp ⟨t, ht g hg, ht x hx⟩
  · intro h
    induction xs with
    | nil => exact ⟨0, by simp [Joint]⟩
    | cons g xs ih =>
      obtain ⟨u, hu⟩ := ih (fun a ha b hb ↦ h a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb))
      let y : Grid := ⟨cycleLength xs, u, cycle_pos xs⟩
      have compat : compatible g y = true := decide_eq_true (compatible_cycle g xs hu
        (fun x hx ↦ h g List.mem_cons_self x (List.mem_cons_of_mem _ hx)))
      obtain ⟨t, hg, hy⟩ := (coincidence g y).mpr compat
      exact ⟨t, List.forall_mem_cons.mpr ⟨hg, (joint_solutions hu t).mpr hy⟩⟩

theorem first_joint_after {xs : List Grid} {u : ℤ} (hu : Joint xs u) (a : ℤ) :
    IsLeast {t : ℤ | a ≤ t ∧ Joint xs t} (a + (u - a) % (cycleLength xs : ℤ)) := by
  let p : ℤ := cycleLength xs
  have hp : 0 < p := by unfold p; exact_mod_cast cycle_pos xs
  have hrem := Int.emod_nonneg (u - a) hp.ne'
  have hlt := Int.emod_lt_of_pos (u - a) hp
  have hit : Joint xs (a + (u - a) % p) := by
    apply (joint_solutions hu _).mpr
    have d := Int.modEq_iff_dvd.mp (Int.mod_modEq (u - a) p).symm
    convert d using 1
    ring
  refine ⟨⟨le_add_of_nonneg_right hrem, hit⟩, ?_⟩
  intro t ht
  have lo : a ≤ t := ht.1
  change a + (u - a) % p ≤ t
  by_contra! lt
  have diff := (joint_solutions ht.2 _).mp hit
  have bound : p ≤ a + (u - a) % p - t := Int.le_of_dvd (by omega) diff
  omega

theorem least_cycle {xs : List Grid} {u : ℤ} (hu : Joint xs u) :
    IsLeast {n : ℕ | 0 < n ∧ ∀ t : ℤ, Joint xs (t + n) ↔ Joint xs t} (cycleLength xs) := by
  refine ⟨⟨cycle_pos xs, ?_⟩, ?_⟩
  · intro t
    rw [joint_solutions hu, joint_solutions hu,
      show t + (cycleLength xs : ℤ) - u = t - u + cycleLength xs by ring]
    simp
  · intro n hn
    have h := (joint_solutions hu _).mp ((hn.2 u).mpr hu)
    rw [add_sub_cancel_left] at h
    exact Nat.le_of_dvd hn.1 (by exact_mod_cast h)

def threeLayers (a : ℤ) : List Grid := [⟨4, 1, by decide⟩, ⟨6, 3, by decide⟩, ⟨9, a, by decide⟩]

theorem three_layers : (∀ t, Joint (threeLayers 0) t ↔ (36 : ℤ) ∣ t - 9) ∧
    ¬ ∃ t, Joint (threeLayers 1) t := by
  have h : Joint (threeLayers 0) 9 := by simp [Joint, threeLayers, Grid.Hit] <;> decide
  constructor
  · intro t
    rw [joint_solutions h, show cycleLength (threeLayers 0) = 36 by decide]
    norm_num
  · rw [joint_iff]
    intro hbad
    have e := hbad ⟨6, 3, by decide⟩ (by simp [threeLayers])
      ⟨9, 1, by decide⟩ (by simp [threeLayers])
    exact absurd e (by decide)

end Musiclib.Meter
