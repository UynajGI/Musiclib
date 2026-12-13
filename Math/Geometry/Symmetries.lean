import Math.Geometry.OrbitDistance

namespace Musiclib.Math.Geometry.VoiceLeading.Shapes
open scoped ENNReal
open Dyad
noncomputable section

variable {n : ℕ} {p : ℝ≥0∞} {b : Bool}

theorem ordered_octaves (hp : p = ∞ ∨ 0 < p.toReal) (x y : Fin n → ℝ) :
    IsLeast (Set.range (liftCost p x y (Equiv.refl _)))
      (dist (pitchClasses p x) (pitchClasses p y)) := by
  refine ⟨⟨octaves x y (Equiv.refl _),(fixed_attains hp x y (Equiv.refl _)).symm⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  exact fixed_le hp x y (Equiv.refl _) k

theorem octave_zero [Fact (1 ≤ p)] (hp : p = ∞ ∨ 0 < p.toReal) (x y : Fin n → ℝ) :
    dist (pitchClasses p x) (pitchClasses p y) = 0 ↔
      ∃ k : Fin n → ℤ, ∀ i, x i = y i + 12 * (k i : ℝ) := by
  have h := ordered_octaves hp x y
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := h.1
    have eq : (WithLp.toLp p x : PiLp p (fun _ : Fin n ↦ ℝ)) =
        WithLp.toLp p (fun i ↦ y i + 12 * (k i : ℝ)) := dist_eq_zero.mp (hk.trans hz)
    exact ⟨k,fun i ↦ congrArg (fun v : PiLp p (fun _ : Fin n ↦ ℝ) ↦ v i) eq⟩
  rintro ⟨k,hk⟩
  have low := h.2 (Set.mem_range_self k)
  change dist (pitchClasses p x) (pitchClasses p y) ≤
    dist (WithLp.toLp p x : PiLp p (fun _ : Fin n ↦ ℝ))
      (WithLp.toLp p (fun i ↦ y i + 12 * (k i : ℝ))) at low
  rw [← funext hk,dist_self] at low
  exact le_antisymm low dist_nonneg

theorem plain_stabilizer (b : Bool) (x : Voicing n p) (e : Equiv.Perm (Fin n)) :
    run (permute b e) x = x ↔ e ∈ stabilizer x := by
  rw [reorder_eq]
  exact ⟨fun h i ↦ congrArg (fun v : Voicing n p ↦ v i) h,
    fun h ↦ congrArg (WithLp.toLp p) (funext h)⟩

theorem fixing_iff (x : Voicing n p) (m : Mode n b) (t : PC) : run (m,t) x = x ↔
    ∀ i, x i - orient m.2.val (x (m.1 i)) = t := by
  constructor
  · intro h i
    have hi := congrArg (fun v : Voicing n p ↦ v i) h
    change run (m,t) x i = x i at hi
    rw [coord] at hi
    exact sub_eq_iff_eq_add'.mpr hi.symm
  intro h
  ext i
  rw [coord]
  exact (sub_eq_iff_eq_add'.mp (h i)).symm

theorem anchored (x : Voicing n p) (m : Mode n b) (a : Fin n) :
    (∃! t : PC, run (m,t) x = x) ↔ ∀ i,
      x i - x a = orient m.2.val (x (m.1 i)) - orient m.2.val (x (m.1 a)) := by
  constructor
  · rintro ⟨t,h,_⟩ i
    have eq := (fixing_iff x m t).mp h
    exact sub_eq_sub_iff_sub_eq_sub.mp ((eq i).trans (eq a).symm)
  intro h
  refine ⟨x a - orient m.2.val (x (m.1 a)), (fixing_iff ..).mpr ?_, ?_⟩
  · exact fun i ↦ sub_eq_sub_iff_sub_eq_sub.mp (h i)
  exact fun t ht ↦ ((fixing_iff x m t).mp ht a).symm

def pair (a : PC) : Voicing 2 ∞ := WithLp.toLp ∞ ![0,a]

def swapMode : Mode 2 false := (Equiv.swap 0 1,⟨false,by simp⟩)

theorem swapped (a t : PC) : run (swapMode,t) (pair a) = pair a ↔ t = a ∧ a + a = 0 := by
  have eq : run (swapMode,t) (pair a) = pair a ↔ a + t = 0 ∧ 0 + t = a := by
    constructor
    · intro h
      exact ⟨congrArg (fun v : Voicing 2 ∞ ↦ v 0) h,congrArg (fun v : Voicing 2 ∞ ↦ v 1) h⟩
    rintro ⟨h,k⟩
    ext i
    fin_cases i
    · exact h
    exact k
  rw [eq,zero_add]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨h,rfl⟩

theorem reflected (a : PC) :
    run (((Equiv.swap 0 1,⟨true,fun h ↦ h⟩),a) : Move 2 true) (pair a) = pair a := by
  ext i
  rw [coord]
  fin_cases i <;> simp [orient,pair]

theorem extra_symmetry :
    let a : PC := ((6 : ℝ) : PC)
    (¬∃ e ∈ stabilizer (pair a), e ≠ 1) ∧ a ≠ 0 ∧ run (swapMode,a) (pair a) = pair a := by
  intro a
  have ne : a ≠ 0 := by
    intro e
    have h := (AddCircle.norm_coe_eq_abs_iff 12 (by norm_num) (x := (6 : ℝ))).mpr (by norm_num)
    change ‖a‖ = |(6:ℝ)| at h
    rw [e,norm_zero] at h
    norm_num at h
  refine ⟨?_,ne,(swapped ..).mpr ⟨rfl,?_⟩⟩
  · rw [collision_iff]
    rintro ⟨i,j,hij,eq⟩
    fin_cases i <;> fin_cases j <;> simp [pair,ne,Ne.symm ne] at hij eq
  change ((6:ℝ) : PC) + ((6:ℝ) : PC) = 0
  rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
  exact ⟨1,by norm_num⟩

end
end Musiclib.Math.Geometry.VoiceLeading.Shapes
