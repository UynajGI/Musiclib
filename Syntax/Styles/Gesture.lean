import Math.Observation
import Mathlib.Topology.Path
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Musiclib.Syntax.Styles.Gesture
open scoped unitInterval
open Musiclib.Math.Observation

variable {X M P : Type*} [TopologicalSpace X] {a b c d : X}

structure Timing where
  warp : I → I
  smoothTime : Continuous warp
  forward : StrictMono warp
  first : warp 0 = 0
  last : warp 1 = 1

def retime (p : Path a b) (f : Timing) : Path a b :=
  p.reparam f.warp f.smoothTime f.first f.last

theorem retime_range (p : Path a b) (f : Timing) : Set.range (retime p f) = Set.range p :=
  Path.range_reparam p f.smoothTime f.first f.last

theorem retime_order (f : Timing) (i j : I) : f.warp i < f.warp j ↔ i < j :=
  f.forward.lt_iff_lt

def Joined (p : Path a b) (q : Path c d) (r : Path a d) : Prop :=
  (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → r.extend t = p.extend (2 * t)) ∧
  (∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → r.extend t = q.extend (2 * t - 1))

theorem joined_iff (p : Path a b) (q : Path c d) : (∃ r, Joined p q r) ↔ b = c := by
  constructor
  · rintro ⟨r, l, h⟩
    have e := (l (1 / 2) (by norm_num) le_rfl).symm.trans (h _ le_rfl (by norm_num))
    norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self,
      Path.extend_zero, Path.extend_one] at e
    exact e
  · rintro rfl
    exact ⟨p.trans q, fun _ _ ht ↦ p.extend_trans_of_le_half q ht,
      fun _ ht _ ↦ p.extend_trans_of_half_le q ht⟩

theorem reverse_join (p : Path a b) (q : Path b d) :
    (p.trans q).symm = q.symm.trans p.symm ∧ (p.trans q).symm.symm = p.trans q :=
  ⟨Path.trans_symm p q, Path.symm_symm _⟩

theorem reverse_iff (p : Path a b) (f : Timing) (t : I) (x : X) :
    (retime p f).symm t = x ↔ p (f.warp (σ t)) = x := Iff.rfl

theorem reverse_order (f : Timing) (i j : I) : f.warp (σ i) < f.warp (σ j) ↔ j < i := by
  rw [retime_order, unitInterval.symm_lt_symm]

def Timing.mirror (f : Timing) : Timing where
  warp := fun t ↦ σ (f.warp (σ t))
  smoothTime := unitInterval.continuous_symm.comp (f.smoothTime.comp unitInterval.continuous_symm)
  forward := fun _ _ h ↦
    unitInterval.symm_lt_symm.mpr (f.forward (unitInterval.symm_lt_symm.mpr h))
  first := by rw [unitInterval.symm_zero, f.last, unitInterval.symm_one]
  last := by rw [unitInterval.symm_one, f.first, unitInterval.symm_zero]

theorem reverse_retimed (p : Path a b) (f : Timing) :
    (retime p f).symm = retime p.symm f.mirror := by
  apply Path.ext
  funext t
  change p (f.warp (σ t)) = p (σ (σ (f.warp (σ t))))
  rw [unitInterval.symm_symm]

theorem reverse_same_clock_iff {p : Path a b} (hp : Function.Injective p) (f : Timing) :
    (retime p f).symm = retime p.symm f ↔ ∀ t, f.warp (σ t) = σ (f.warp t) := by
  constructor
  · intro eq t
    exact hp (congrArg (fun q : Path b a ↦ q t) eq)
  · intro commutes
    apply Path.ext
    funext t
    exact congrArg p (commutes t)

inductive Role where
  | cue | conducting | dance | playing

structure Action (M X : Type*) [TopologicalSpace X] where
  role : Role
  origin : X
  finish : X
  motion : Path origin finish
  mark : M → I
  start : ℝ
  span : ℝ
  positive : 0 < span

def pose (g : Action M X) (m : M) := g.motion (g.mark m)

def onset (g : Action M X) (m : M) := g.start + g.span * (g.mark m : ℝ)

theorem onset_order (g : Action M X) (i j : M) : onset g i < onset g j ↔ g.mark i < g.mark j := by
  have clock : StrictMono (fun t : ℝ ↦ g.start + g.span * t) :=
    fun _ _ h ↦ add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left h g.positive)
  change _ ↔ (g.mark i : ℝ) < (g.mark j : ℝ)
  unfold onset
  exact clock.lt_iff_lt

def Synchronous (play : P → Action M X) (tol : P → ℝ) : Prop :=
  ∃ beat : M → ℝ, ∀ m i, onset (play i) m - tol i ≤ beat m ∧ beat m ≤ onset (play i) m + tol i

theorem sync_iff [Nonempty P] (play : P → Action M X) (tol : P → ℝ) :
    Synchronous play tol ↔
    ∀ m i j, onset (play i) m - onset (play j) m ≤ tol i + tol j := by
  constructor
  · rintro ⟨beat, h⟩ m i j
    linarith only [(h m i).1, (h m j).2]
  · intro pair
    let lower := fun (m : M) (i : P) ↦ onset (play i) m - tol i
    have bound (m : M) (j : P) : ∀ t ∈ Set.range (lower m), t ≤ onset (play j) m + tol j := by
      rintro _ ⟨i, rfl⟩
      unfold lower
      linarith only [pair m i j]
    refine ⟨fun m ↦ sSup (Set.range (lower m)), fun m i ↦ ?_⟩
    exact ⟨le_csSup ⟨_, bound m i⟩ (Set.mem_range_self i),
      csSup_le (Set.range_nonempty (lower m)) (bound m i)⟩

theorem exact_sync_iff [Nonempty P] (play : P → Action M X) :
    Synchronous play (fun _ ↦ 0) ↔ ∀ m i j, onset (play i) m = onset (play j) m := by
  rw [sync_iff]
  constructor
  · intro h m i j
    linarith only [h m i j, h m j i]
  · intro h m i j
    rw [h m i j, sub_self, add_zero]

inductive Channel where
  | vision | touch | hearing

def Recoverable {S Z : Type*} {Y : Channel → Type*} (q : ∀ k, S → Y k) (f : S → Z) :=
  ∀ k, ∃! read, Factors (q k) f read

theorem recoverable_iff {S Z : Type*} {Y : Channel → Type*} (q : ∀ k, S → Y k) (f : S → Z) :
    Recoverable q f ↔ ∀ k x y, q k x = q k y → f x = f y := by
  simp only [Recoverable, unique_factor_iff]

def relative (base : M) (g : Action M X) (m : M) := onset g m - onset g base

universe uM uX

def Output (M : Type uM) (X : Type uX) : Channel → Type (max uM uX)
  | .vision => (M → ℝ) × (M → X)
  | .touch => ULift.{uX} (M → ℝ)
  | .hearing => ULift.{uX} ((M → ℝ) × ℝ)

def channels (base : M) (frequency : Action M X → ℝ) : ∀ k, Action M X → Output M X k
  | .vision => fun g ↦ (onset g, pose g)
  | .touch => fun g ↦ ULift.up (relative base g)
  | .hearing => fun g ↦ ULift.up (onset g, frequency g)

theorem rhythm_iff {Z : Type*} (base : M) (frequency : Action M X → ℝ) (f : Action M X → Z) :
    Recoverable (channels base frequency) f ↔ ∃! read, Factors (relative base) f read := by
  rw [recoverable_iff, unique_factor_iff]
  constructor
  · intro h x y he
    exact h .touch x y (congrArg ULift.up he)
  · intro h k x y he
    apply h x y
    cases k with
    | touch => exact congrArg ULift.down he
    | vision =>
      have ho : onset x = onset y := congrArg Prod.fst he
      funext m
      simp only [relative, ho]
    | hearing =>
      have ho : onset x = onset y := congrArg Prod.fst (congrArg ULift.down he)
      funext m
      simp only [relative, ho]

theorem recovers_intervals (base : M) (frequency : Action M X → ℝ) (i j : M) :
    Recoverable (channels base frequency) (fun g ↦ onset g j - onset g i) := by
  rw [rhythm_iff, unique_factor_iff]
  intro x y h
  have hi := congrFun h i
  have hj := congrFun h j
  unfold relative at hi hj
  linarith only [hi, hj]

namespace Example

def threeBeatGesture : Action (Fin 3) Unit where
  role := .playing
  origin := ()
  finish := ()
  motion := Path.refl ()
  mark := fun beat ↦ ⟨(beat.val : ℝ) / 2, by fin_cases beat <;> norm_num⟩
  start := 0
  span := 2
  positive := by norm_num

theorem threeBeatTiming : onset threeBeatGesture 0 = 0 ∧
    onset threeBeatGesture 1 = 1 ∧ onset threeBeatGesture 2 = 2 := by
  norm_num [onset, threeBeatGesture]

theorem threeBeatInterval :
    Recoverable (channels (0 : Fin 3) (fun _ : Action (Fin 3) Unit ↦ 440))
      (fun g ↦ onset g 2 - onset g 0) :=
  recovers_intervals (0 : Fin 3) (fun _ : Action (Fin 3) Unit ↦ 440) 0 2

def duet (delay : ℝ) (player : Bool) : Action (Fin 3) I where
  role := if player then .playing else .conducting
  origin := 0
  finish := 1
  motion := Path.id
  mark := threeBeatGesture.mark
  start := if player then delay else 0
  span := 2
  positive := by norm_num

def accelerating : Timing where
  warp := fun t ↦ t * t
  smoothTime := (continuous_subtype_val.mul continuous_subtype_val).subtype_mk
    (fun t : I ↦ (t * t).property)
  forward := by
    intro i j h
    change (i : ℝ) * i < (j : ℝ) * j
    exact mul_self_lt_mul_self i.property.1 h
  first := zero_mul _
  last := one_mul _

theorem conducting_return :
    let p := (duet 0 false).motion
    let m := (duet 0 false).mark 1
    (retime p accelerating).symm = retime p.symm accelerating.mirror ∧
    ((retime p accelerating).symm m : ℝ) = 1 / 4 ∧
    (retime p.symm accelerating m : ℝ) = 3 / 4 ∧
    (retime p accelerating).symm ≠ retime p.symm accelerating := by
  intro p m
  have half : (m : ℝ) = 1 / 2 := by norm_num [m, duet, threeBeatGesture]
  have left : ((retime p accelerating).symm m : ℝ) = 1 / 4 := by
    change (1 - (m : ℝ)) * (1 - (m : ℝ)) = 1 / 4
    norm_num [half]
  have right : (retime p.symm accelerating m : ℝ) = 3 / 4 := by
    change 1 - (m : ℝ) * m = 3 / 4
    norm_num [half]
  refine ⟨reverse_retimed p accelerating, left, right, fun eq ↦ ?_⟩
  rw [eq, right] at left
  norm_num at left

theorem stationary_return :
    (retime threeBeatGesture.motion accelerating).symm =
      retime threeBeatGesture.motion.symm accelerating ∧
    ¬ ∀ t, accelerating.warp (σ t) = σ (accelerating.warp t) := by
  refine ⟨Path.ext (funext fun _ ↦ rfl), fun symmetric ↦ ?_⟩
  exact conducting_return.2.2.2
    ((reverse_same_clock_iff (p := Path.id) (fun _ _ h ↦ h) accelerating).mpr symmetric)

theorem duet_sync (delay r : ℝ) :
    Synchronous (duet delay) (fun _ ↦ r) ↔ |delay| ≤ r + r := by
  rw [sync_iff, abs_le]
  constructor
  · intro h
    have a := h 0 false true
    have b := h 0 true false
    simp only [onset, duet, Bool.false_eq_true, ite_false, ite_true] at a b
    constructor <;> linarith only [a, b]
  · rintro ⟨a, b⟩ m i j
    cases i <;> cases j <;>
      simp only [onset, duet, Bool.false_eq_true, ite_false, ite_true] <;> linarith only [a, b]

theorem absolute_lost (frequency : Action (Fin 3) I → ℝ) :
    ¬ Recoverable (channels (0 : Fin 3) frequency) (fun g ↦ onset g 0) := by
  rw [rhythm_iff, unique_factor_iff]
  intro h
  have same : relative 0 (duet 1 false) = relative 0 (duet 1 true) := by
    funext m
    simp only [relative, onset, duet, Bool.false_eq_true, ite_false, ite_true]
    linarith
  have e := h _ _ same
  simp only [onset, duet, Bool.false_eq_true, ite_false, ite_true] at e
  linarith

end Example

end Musiclib.Syntax.Styles.Gesture
