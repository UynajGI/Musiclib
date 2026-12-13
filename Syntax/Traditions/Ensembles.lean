import Syntax.Traditions.WestAfrica
import Syntax.Traditions.Clave
import Syntax.Traditions.Accompaniment
import Math.Global.Gamelan
import Mathlib.Data.List.Rotate

namespace Musiclib.Syntax.Traditions.Ensembles
open Pulse Accompaniment Clave

variable {n : ℕ} [NeZero n]

def stabilizer (p : Pattern n) := Finset.univ.filter fun d ↦ rotate d p = p

theorem phase (p : Pattern n) (a b : ZMod n) :
    rotate a p = rotate b p ↔ a - b ∈ stabilizer p := by
  simp only [stabilizer, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have e := congrArg (rotate (-b)) h
    rw [rotate_add, rotate_add] at e
    have hz : b + -b = (0 : ZMod n) := add_neg_cancel b
    rw [hz, show rotate 0 p = p by simp [rotate]] at e
    have he : a + -b = a-b := by abel
    simpa [he] using e
  · intro h
    have e := congrArg (rotate b) h
    rw [rotate_add, sub_add_cancel] at e
    exact e.symm

theorem unique_answer (p : Pattern n) (allowed : Set (ZMod n)) :
    Set.InjOn (fun d ↦ rotate d p) allowed ↔
    ∀ a ∈ allowed, ∀ b ∈ allowed, a - b ∈ stabilizer p → a = b := by
  constructor
  · exact fun h a ha b hb e ↦ h ha hb ((phase p a b).mpr e)
  · exact fun h a ha b hb e ↦ h a ha b hb ((phase p a b).mp e)

theorem unique_finite (p : Pattern n) (allowed : Finset (ZMod n))
    (h : ∀ a ∈ allowed, ∀ b ∈ allowed, a-b ∈ stabilizer p → a=b) :
    (allowed.image fun d ↦ rotate d p).card = allowed.card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb e
  exact h a ha b hb ((phase p a b).mp e)

def pairOrbit (p q : Pattern n) :=
  Finset.univ.image fun d ↦ (rotate d p, rotate d q)

theorem fixed_origin (p q : Pattern n) : rotate 0 p = q ↔ p = q := by simp [rotate]

set_option maxHeartbeats 2000000 in
theorem latin : stabilizer son = {0} ∧ stabilizer rumba = {0} ∧
    (pairOrbit son son).card = 16 ∧ (pairOrbit rumba rumba).card = 16 ∧
    stabilizer primeira = {0,8} ∧ stabilizer segunda = {0,8} ∧
    (pairOrbit primeira segunda).card = 8 ∧ stabilizer beat = {0,4,8,12} ∧
    stabilizer batida = {0} ∧ (pairOrbit beat batida).card = 16 ∧
    (pairOrbit beat beat).card = 4 := by decide +kernel

def gaps16 (p : Pattern 16) :=
  List.zipWith (fun x y ↦ y - x) (slots p) ((slots p).tail ++ [16])

theorem same_gaps : gaps16 son = [3,3,4,2,4] ∧ gaps16 rumba = [3,4,3,2,4] ∧
    (gaps16 son).Perm (gaps16 rumba) ∧
    (∀ i : Fin 5, (gaps16 son).rotate i.val ≠ gaps16 rumba) ∧
    ∀ d : ZMod 16, rotate d son ≠ rumba := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  change List.Perm [3,3,4,2,4] [3,4,3,2,4]
  exact .cons 3 (.swap _ _ _)

def pipes (ranges : Bool → Set ℤ) (notes : List ℤ) (first : Bool) :=
  ∀ i : Fin notes.length, notes.get i ∈ ranges (if i.val % 2 = 0 then first else !first)

theorem playable (r : Bool → Set ℤ) (xs : List ℤ) :
    (∃ b, pipes r xs b) ↔ pipes r xs false ∨ pipes r xs true := by
  constructor
  · rintro ⟨b,h⟩; cases b <;> simp [h]
  · rintro (h | h); exact ⟨false,h⟩; exact ⟨true,h⟩

theorem pipes_example : pipes (fun b ↦ {if b then 2 else 1}) [1,2,1] false ∧
    ¬ pipes (fun b ↦ {if b then 2 else 1}) [1,2,1] true := by
  unfold pipes
  simp only [Set.mem_singleton_iff]
  decide

def position (first : Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then first else !first

def handNotes (x y : ℤ) (first : Bool) (notes : List ℤ) : Bool :=
  notes.all fun n ↦ decide (if position first n.toNat then n = x else n = y)

theorem alternatingHands (x y : ℤ) (hxy : x ≠ y) (notes : List ℤ) :
    handNotes x y true notes = true ↔ handNotes y x false notes = true := by
  simp only [handNotes, List.all_eq_true, decide_eq_true_eq]
  constructor <;> intro h n hn <;> specialize h n hn <;>
    by_cases hp : position true n.toNat <;> simp [position, hp] at h ⊢ <;> tauto

inductive Pathet where | lima | nem | barang deriving DecidableEq

def keys : Pathet → Finset ℕ
  | .barang => {2,3,5,6,7}
  | _ => {1,2,3,5,6}

theorem shared_keys (xs : Finset ℕ) :
    (xs ⊆ keys .lima ∧ xs ⊆ keys .nem ∧ xs ⊆ keys .barang) ↔ xs ⊆ {2,3,5,6} := by
  have h : keys .lima ∩ keys .barang = {2,3,5,6} := by decide
  rw [← h]
  constructor
  · exact fun e x hx ↦ Finset.mem_inter.mpr ⟨e.1 hx,e.2.2 hx⟩
  · intro e
    exact ⟨fun _ hx ↦ (Finset.mem_inter.mp (e hx)).1,
      fun _ hx ↦ (Finset.mem_inter.mp (e hx)).1, fun _ hx ↦ (Finset.mem_inter.mp (e hx)).2⟩

theorem pathet_observation :
    keys .lima = keys .nem ∧ (7 : ℕ) ∈ keys .barang ∧ (7 : ℕ) ∉ keys .lima := by decide

theorem gong (a b c d k : ℕ) :
    ([a,b,c,d].scanl (· + ·) 0).map (· * k) =
      [a*k,b*k,c*k,d*k].scanl (· + ·) 0 := by simp [List.scanl, add_mul]

theorem shumba : stabilizer WestAfrica.bell = {0} ∧
    stabilizer ({0,1,3,4} : Pattern 6) ∩ stabilizer {0,2,4} = {0} ∧
    rotate 1 ({0,3} : Pattern 6) = {1,4} ∧ rotate 1 ({1,4} : Pattern 6) ≠ {0,3} ∧
    rotate 2 ({1,4} : Pattern 6) = {0,3} := by decide +kernel

theorem aka (a b : Set ℤ) :
    (∀ x : ℤ, ∀ i j : Bool, x ∈ (if i then a else b) →
      x ∈ (if j then a else b) → i = j) ↔ Disjoint a b := by
  rw [Set.disjoint_left]
  constructor
  · intro h x hx hy
    exact Bool.true_ne_false (h x true false hx hy)
  · intro h x i j hi hj
    cases i <;> cases j
    · rfl
    · exact (h hj hi).elim
    · exact (h hi hj).elim
    · rfl

inductive Kinit where | tizita | bati | ambassel | anchiHoye

def pitchesAt (table : Kinit → Fin 5 ↪ ℤ) (m : Kinit) (t : ℤ) := fun i ↦ t + table m i

theorem kinit_shift (table : Kinit → Fin 5 ↪ ℤ) (m : Kinit) (t d : ℤ) :
    Function.Injective (pitchesAt table m t) ∧
    ∀ i, pitchesAt table m (t+d) i = pitchesAt table m t i + d := by
  exact ⟨fun _ _ e ↦ (table m).injective (add_left_cancel e),
    fun i ↦ by unfold pitchesAt; omega⟩

end Musiclib.Syntax.Traditions.Ensembles

namespace Musiclib.Syntax.Traditions.WestAfrica
open Pulse

theorem phase_unique {n : ℕ} [NeZero n] (p : Pattern n) (allowed : Finset (ZMod n))
    (h : ∀ a ∈ allowed, ∀ b ∈ allowed, a - b ∈ Ensembles.stabilizer p → a = b) :
    (allowed.image fun d ↦ rotate d p).card = allowed.card :=
  Ensembles.unique_finite p allowed h

end Musiclib.Syntax.Traditions.WestAfrica
