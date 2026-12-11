import Math.Rhythm.Basic
import Mathlib.Data.List.Rotate

/-! # Bjorklund's two-column grouping algorithm

E. Bjorklund introduced the timing problem in *The Theory of Rep-Rate Pattern
Generation in the SNS Timing System* (2003). The grouping order and one-remainder
stopping rule here follow Godfried Toussaint, *The Euclidean Algorithm Generates
Traditional Musical Rhythms*, Bridges 2005, extended version, §§2, 4: <https://cgm.cs.mcgill.ca/~godfried/publications/banff-extended.pdf>.
The first column is read before the second in each pair. The output begins at the first
surviving column, so its first slot need not be the lower mechanical phase.
-/

namespace Musiclib.Math.Rhythm.Bjorklund

/-- Decode a paired column as `10`, and an unpaired column as its original label. -/
private def expand (leftover : Bool) : Bool → List Bool
  | true => [true, false]
  | false => [leftover]

/-- Order of `a` columns of the first kind and `b` of the second. Each round pairs as
many columns as possible and keeps the unpaired columns on the right. Unwinding the
rounds concatenates the constituent words. A single remainder is left at the end. -/
def group (a b : ℕ) : List Bool :=
  if a = 0 ∨ b ≤ 1 then List.replicate a true ++ List.replicate b false
  else if a ≤ b then (group a (b-a)).flatMap (expand false)
  else (group b (a-b)).flatMap (expand true)
termination_by a+b
decreasing_by all_goals omega

/-- `k` attack columns followed initially by `n-k` rest columns. -/
def word (n k : ℕ) : List Bool := group k (n-k)

private theorem counts_expand (c : Bool) (w : List Bool) :
    (w.flatMap (expand c)).count true = w.count true + (if c then w.count false else 0) ∧
    (w.flatMap (expand c)).count false = w.count true + (if c then 0 else w.count false) := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> cases c <;> simp_all [expand] <;> omega

theorem group_counts (a b : ℕ) : (group a b).count true = a ∧ (group a b).count false = b := by
  rw [group]
  split
  · simp [List.count_replicate]
  · split
    · have h := counts_expand false (group a (b-a))
      have ih := group_counts a (b-a)
      simp_all
    · have h := counts_expand true (group b (a-b))
      have ih := group_counts b (a-b)
      simp_all; omega
termination_by a+b
decreasing_by all_goals omega

private theorem count_length (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp_all <;> omega

theorem group_length (a b : ℕ) : (group a b).length = a+b := by
  rw [← count_length, (group_counts a b).1, (group_counts a b).2]

/-- A word follows the rotation `x ↦ x-a mod (a+b)` in natural coordinates. The low
interval `[0,a)` emits an attack and the high interval `[a,a+b)` emits a rest. -/
private inductive Run (a b : ℕ) : List Bool → ℕ → ℕ → Prop where
  | nil (x) : Run a b [] x x
  | hit {w x y} : x < a → Run a b w (x+b) y → Run a b (true :: w) x y
  | rest {w x y} : a ≤ x → x < a+b → Run a b w (x-a) y → Run a b (false :: w) x y

private theorem Run.append {a b u v x y z} (hu : Run a b u x y) (hv : Run a b v y z) :
    Run a b (u++v) x z := by
  induction hu with
  | nil => exact hv
  | hit h _ ih => exact .hit h (ih hv)
  | rest h h' _ ih => exact .rest h h' (ih hv)

private theorem rotate_expand {u v : List Bool} (h : u.IsRotated v) (c : Bool) :
    (u.flatMap (expand c)).IsRotated (v.flatMap (expand c)) := by
  obtain ⟨i, hi, rfl⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hi, List.flatMap_append]
  conv_lhs => rw [← List.take_append_drop i u, List.flatMap_append]
  exact List.isRotated_append

/-- When `a ≤ b`, first return to `[0,b)` expands a low-interval step into `10`. -/
private theorem expand_right {a b w x y} (hab : a ≤ b) (h : Run a (b-a) w x y) :
    Run a b (w.flatMap (expand false)) x y := by
  induction h with
  | nil => exact .nil _
  | @hit w x y hx _ ih =>
    apply Run.hit hx
    apply Run.rest (by omega) (by omega)
    rwa [show x+b-a = x+(b-a) by omega]
  | rest hx hx' _ ih => exact .rest hx (by omega) ih

/-- When `b < a`, the paired column occupies the high end of `[0,a)`. Reflect the
coordinate *on that interval* to keep the paired kind first in the recursive call. -/
private theorem expand_left {a b w x y} (hab : b ≤ a) (h : Run b (a-b) w x y) (hx : x < a) :
    Run a b (w.flatMap (expand true)) (a-1-x) (a-1-y) := by
  induction h with
  | nil => exact .nil _
  | @hit w x y hlt _ ih =>
    apply Run.hit (by omega)
    apply Run.rest (by omega) (by omega)
    rw [show a-1-x+b-a = a-1-(x+(a-b)) by omega]
    exact ih (by omega)
  | @rest w x y hle hlt _ ih =>
    apply Run.hit (by omega)
    rw [show a-1-x+b = a-1-(x-b) by omega]
    exact ih (by omega)

private def HasPhase (a b : ℕ) (u : List Bool) (x : ℕ) :=
  ∃ v, u.IsRotated v ∧ Run a b v x x

/-- The single slot between the two constituents of a pair represents the states left
out of the first-return interval. Moving that slot around the cut recovers its phase. -/
private theorem next_phase {a b u x} (hx : x < a) (hn : u ≠ []) (h : HasPhase a b u x) :
    HasPhase a b u (x+b) := by
  obtain ⟨v, hr, hv⟩ := h
  cases v with
  | nil => exact (hn (List.isRotated_nil_iff.mp hr)).elim
  | cons c v => cases hv with
    | hit h tail => exact ⟨v++[true], hr.trans .cons_append_singleton,
        tail.append (.hit h (.nil _))⟩
    | rest h _ _ => omega

private theorem run_same {a b : ℕ} {c : Bool} {x : ℕ} (h : Run a b [c] x x) (d : ℕ) :
    Run a b (List.replicate d c) x x := by
  induction d with
  | zero => exact .nil _
  | succ d ih => exact h.append ih

private theorem run_hits {a x d : ℕ} (h : x+d ≤ a) :
    Run a 1 (List.replicate d true) x (x+d) := by
  induction d generalizing x with
  | zero => exact .nil _
  | succ d ih => exact .hit (by omega) (by convert ih (x := x+1) (by omega) using 1; omega)

private theorem terminal_phase (a b x : ℕ) (hx : x < a+b) (h : a = 0 ∨ b ≤ 1) :
    HasPhase a b (List.replicate a true ++ List.replicate b false) x := by
  rcases h with rfl | hb
  · simp only [List.replicate_zero, List.nil_append]
    exact ⟨_, .refl _, run_same (.rest (by omega) hx (.nil _)) b⟩
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp only [List.replicate_zero, List.append_nil]
      exact ⟨_, .refl _, run_same (.hit (by omega) (.nil _)) a⟩
    · let u := List.replicate x true
      let v := List.replicate (a-x) true ++ [false]
      have he : List.replicate a true ++ List.replicate 1 false = u++v := by
        simp only [u, v, ← List.append_assoc, ← List.replicate_add]; congr 2; omega
      rw [he]
      refine ⟨v++u, List.isRotated_append, Run.append (y := 0) (Run.append (y := a) ?_ ?_) ?_⟩
      · simpa only [show x+(a-x) = a by omega] using run_hits (a := a) (x := x) (d := a-x) (by omega)
      · exact .rest (by omega) (by omega) (by simp [Run.nil])
      · simpa [u] using run_hits (x := 0) (d := x) (by omega : 0+x ≤ a)

private theorem group_phase (a b x : ℕ) (hx : x < a+b) : HasPhase a b (group a b) x := by
  by_cases ht : a = 0 ∨ b ≤ 1
  · rw [group, ite_eq_left ht]; exact terminal_phase a b x hx ht
  have hn : group a b ≠ [] := by intro he; have := group_length a b; rw [he] at this; simp at this; omega
  by_cases hab : a ≤ b
  · have inside (z : ℕ) (hz : z < b) : HasPhase a b (group a b) z := by
      obtain ⟨w, hr, hw⟩ := group_phase a (b-a) z (by omega)
      rw [group, ite_eq_right ht, ite_eq_left hab]
      exact ⟨_, rotate_expand hr false, expand_right hab hw⟩
    by_cases hl : x < b
    · exact inside x hl
    · have ans := next_phase (x := x-b) (by omega : x-b < a) hn (inside (x-b) (by omega))
      simpa [Nat.sub_add_cancel (by omega : b ≤ x)] using ans
  · have inside (z : ℕ) (hz : z < a) : HasPhase a b (group a b) z := by
      obtain ⟨w, hr, hw⟩ := group_phase b (a-b) (a-1-z) (by omega)
      rw [group, ite_eq_right ht, ite_eq_right hab]
      have eq : a-1-(a-1-z) = z := by omega
      exact ⟨_, rotate_expand hr true, eq ▸ expand_left (by omega) hw (by omega)⟩
    by_cases hl : x < a
    · exact inside x hl
    · have ans := next_phase (x := x-b) (by omega : x-b < a) hn (inside (x-b) (by omega))
      simpa [Nat.sub_add_cancel (by omega : b ≤ x)] using ans
termination_by a+b
decreasing_by all_goals omega

private theorem Run.reverse {a b w x y} (h : Run a b w x y) (hx : x < a+b) :
    Run a b w.reverse (a+b-1-y) (a+b-1-x) := by
  induction h with
  | nil => exact .nil _
  | @hit w x y hlt _ ih =>
    rw [List.reverse_cons]
    apply (ih (by omega)).append
    exact .hit (by omega) (by rw [show a+b-1-(x+b)+b = a+b-1-x by omega]; exact .nil _)
  | @rest w x y hle hlt _ ih =>
    rw [List.reverse_cons]
    apply (ih (by omega)).append
    exact .rest (by omega) (by omega) (by rw [show a+b-1-(x-a)-a = a+b-1-x by omega]; exact .nil _)

/-- At slot `t`, if `j` attacks preceded it, the current state is `x+j*(a+b)-t*a`. -/
private theorem state_at {a b w x y} (h : Run a b w x y) (t : ℕ) (ht : t < w.length) :
    ∃ j z : ℕ, z < a+b ∧ x+j*(a+b) = t*a+z ∧ (w[t] = true ↔ z < a) := by
  induction h generalizing t with
  | nil => simp at ht
  | @hit w x y hx _ ih =>
    cases t with
    | zero => exact ⟨0, x, by omega, by simp, by simp [hx]⟩
    | succ t =>
      obtain ⟨j, z, hz, he, hb⟩ := ih t (by simpa using ht)
      exact ⟨j+1, z, hz, by rw [Nat.add_mul, Nat.add_mul]; omega, hb⟩
  | @rest w x y hx hlt _ ih =>
    cases t with
    | zero => exact ⟨0, x, hlt, by simp, by simp [Nat.not_lt.mpr hx]⟩
    | succ t =>
      obtain ⟨j, z, hz, he, hb⟩ := ih t (by simpa using ht)
      exact ⟨j, z, hz, by rw [Nat.add_mul]; omega, hb⟩

/-- The characteristic word of the existing lower-mechanical onset sequence. -/
def lowerWord (n k : ℕ) : List Bool :=
  List.ofFn fun t : Fin n => decide (∃ i : Fin k, t.val = Euclidean.onset n k i.val)

private theorem run_lower {k b w} (hk : 0 < k) (hw : Run k b w 0 0)
    (hl : w.length = k+b) : w = lowerWord (k+b) k := by
  apply List.ext_getElem (by simp [lowerWord, hl])
  intro t ht ht'
  have tn : t < k+b := hl ▸ ht
  obtain ⟨j, z, hz, he, hb⟩ := state_at hw t ht
  simp only [Nat.zero_add] at he
  simp only [lowerWord, List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [hb]
  constructor
  · intro small
    have lt : t*k+z < (k+b)*k := by
      have h := Nat.mul_le_mul_right k (show t+1 ≤ k+b by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      omega
    have hj : j < k := by
      exact Nat.lt_of_mul_lt_mul_right (show j*(k+b) < k*(k+b) by rwa [he, Nat.mul_comm k (k+b)])
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [Euclidean.onset_eq _ _ _ hj.le, he, Nat.mul_comm t k, Nat.mul_add_div hk, Nat.div_eq_of_lt small, Nat.add_zero]
  · rintro ⟨⟨i, hi⟩, hfloor⟩
    rw [Euclidean.onset_eq _ _ _ hi.le] at hfloor
    let r := i*(k+b)%k
    have hr : r < k := Nat.mod_lt _ hk
    have er : i*(k+b) = t*k+r := by
      have h := Nat.mod_add_div (i*(k+b)) k
      rw [← hfloor, Nat.mul_comm k t] at h
      dsimp [r]; omega
    have ij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have le := Nat.mul_le_mul_right (k+b) (show i+1 ≤ j by omega)
        rw [Nat.add_mul, Nat.one_mul] at le; omega
      · exact h
      · have le := Nat.mul_le_mul_right (k+b) (show j+1 ≤ i by omega)
        rw [Nat.add_mul, Nat.one_mul] at le; omega
    subst j; omega

/-- The unmodified Bjorklund word is a *forward* cyclic rotation of the existing
lower mechanical rhythm. The witness is the number of slots to rotate left. -/
theorem word_isRotated_lower {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (word n k).IsRotated (lowerWord n k) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have he : word (k+b) k = group k b := by simp [word]
  rw [he]
  obtain ⟨w, hr, h⟩ := group_phase k b 0 (by omega)
  exact run_lower hk h (hr.perm.length_eq.symm.trans (group_length k b)) ▸ hr

/-- Reading the original grouping backwards gives the same cyclic rhythm. Reflection
of the rotation coordinate sends the terminal state `k+b-1` to the lower phase `0`. -/
theorem reverse_word_isRotated_lower {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (word n k).reverse.IsRotated (lowerWord n k) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkn
  simp only [word, Nat.add_sub_cancel_left]
  obtain ⟨w, hr, h⟩ := group_phase k b (k+b-1) (by omega)
  have rev : Run k b w.reverse 0 0 := by simpa using h.reverse (by omega)
  rw [← run_lower hk rev (by rw [List.length_reverse, ← hr.perm.length_eq, group_length])]
  exact hr.reverse

@[simp] theorem word_zero (n : ℕ) : word n 0 = List.replicate n false := by
  simp [word, group]

@[simp] theorem lowerWord_zero (n : ℕ) : lowerWord n 0 = List.replicate n false := by
  simp [lowerWord, List.ofFn_const]

@[simp] theorem word_full (n : ℕ) : word n n = List.replicate n true := by
  simp [word, group]

theorem word_length {n k : ℕ} (hkn : k ≤ n) : (word n k).length = n := by
  rw [word, group_length]; omega

/-- First left rotation of the emitted word matching the lower phase, found by a
bounded search over slots. This also fixes the choice of cut for periodic words. -/
def phaseCut (n k : ℕ) : ℕ :=
  let w := word n k
  let lower := lowerWord n k
  (List.range n).findIdx fun t => w.rotate t == lower

theorem phaseCut_spec {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    phaseCut n k < n ∧ (word n k).rotate (phaseCut n k) = lowerWord n k := by
  obtain ⟨r, hr⟩ := word_isRotated_lower hk hkn
  let p := fun t => (word n k).rotate t == lowerWord n k
  have ex : ∃ t ∈ List.range n, p t := by
    refine ⟨r%n, List.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    change ((word n k).rotate (r%n) == lowerWord n k) = true
    have cut := List.rotate_mod (word n k) r
    rw [word_length hkn] at cut
    simp [cut, hr]
  have bound := List.findIdx_lt_length_of_exists ex
  have matchAt := List.findIdx_getElem (w := bound)
  exact ⟨by simpa [phaseCut, p] using bound, by simpa [phaseCut, p] using matchAt⟩

/-- The actual sounding slots of a word, at the cut at which it was emitted. -/
def sounding (n : ℕ) [NeZero n] (w : List Bool) : Finset (ZMod n) :=
  Finset.univ.filter fun x => w[x.val]? = some true

open Musiclib.Math.Tuning.Scale

private theorem rotated_me {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ≤ n)
    {w : List Bool} (h : w.IsRotated (lowerWord n k)) :
    ∃ s : Cyclic k n, MaximallyEven s ∧
      sounding n w = (Finset.range k).image (fun i ↦ (s.pitch i : ZMod n)) := by
  obtain ⟨r, hr⟩ := h
  have hl : w.length = n := by simpa [lowerWord] using congrArg List.length hr
  refine ⟨mechanical k n hk hkn r, mechanical_me hk hkn r, ?_⟩
  ext z
  let u := z-(r : ZMod n)
  have uz : u+(r : ZMod n) = z := sub_add_cancel ..
  have pos : (u.val+r)%n = z.val := by
    simpa only [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod] using congrArg ZMod.val uz
  have read := List.getElem?_rotate (l := w) (n := r) (m := u.val) (hl ▸ u.val_lt)
  rw [hr, hl, pos] at read
  have low : u.val < (lowerWord n k).length := by simpa [lowerWord] using u.val_lt
  simp only [sounding, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  rw [← read, List.getElem?_eq_getElem low]
  simp only [lowerWord, List.getElem_ofFn, Option.some.injEq, decide_eq_true_eq]
  have pitch (i : ℕ) (hi : i < k) : ((mechanical k n hk hkn r).pitch i : ZMod n) =
      (Euclidean.onset n k i : ZMod n) + r := by
    simp only [mechanical, ← Euclidean.onset_floorPitch n k i hi.le]; push_cast; abel
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, by rw [pitch _ i.isLt, ← hi, ZMod.natCast_zmod_val, uz]⟩
  · rintro ⟨i, hi, he⟩
    rw [pitch i hi] at he
    have eu : (Euclidean.onset n k i : ZMod n) = u := eq_sub_iff_add_eq.mpr he
    have bound : Euclidean.onset n k i < n := by
      rw [Euclidean.onset_eq _ _ _ hi.le, Nat.div_lt_iff_lt_mul hk, Nat.mul_comm n k]
      exact Nat.mul_lt_mul_of_pos_right hi (NeZero.pos n)
    refine ⟨⟨i, hi⟩, ?_⟩
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt bound] using congrArg ZMod.val eu.symm

/-- The sounding slots of the raw Bjorklund word form a maximally even scale, including
noncoprime parameters. The lift translates the floor model by the rotation witness. -/
theorem word_maximallyEven {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ≤ n) :
    ∃ s : Cyclic k n, MaximallyEven s ∧
      sounding n (word n k) = (Finset.range k).image (fun i ↦ (s.pitch i : ZMod n)) :=
  rotated_me hk hkn (word_isRotated_lower hk hkn)

/-- The same maximally even conclusion for reversed time order. -/
theorem reverse_word_maximallyEven {n k : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ≤ n) :
    ∃ s : Cyclic k n, MaximallyEven s ∧
      sounding n (word n k).reverse = (Finset.range k).image (fun i ↦ (s.pitch i : ZMod n)) :=
  rotated_me hk hkn (reverse_word_isRotated_lower hk hkn)

-- The literal outputs in Toussaint §§2, 4, with their forward cuts into the lower phase.
example : word 8 3 = [true,false,false,true,false,false,true,false] := by decide +kernel
example : phaseCut 8 3 = 6 := by decide +kernel
example : word 13 5 = [true,false,false,true,false,true,false,false,true,false,true,false,false] := by
  decide +kernel
example : phaseCut 13 5 = 3 := by decide +kernel
example : word 8 5 = [true,false,true,true,false,true,true,false] := by decide +kernel
example : word 16 6 = (List.replicate 2 ((word 8 3).rotate 3)).flatten := by decide +kernel

end Musiclib.Math.Rhythm.Bjorklund
