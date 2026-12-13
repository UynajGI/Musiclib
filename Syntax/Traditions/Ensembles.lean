import Syntax.Traditions.WestAfrica
import Syntax.Traditions.Clave
import Syntax.Traditions.Accompaniment
import Math.Global.Gamelan
import Math.Meter.LayerFamily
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
    exact e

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
    by_cases hp : n.toNat % 2 = 0 <;> simpa [position, hp] using h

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

open Musiclib.Global.Gamelan

def sounding (u : Tuning 7) (m : Pathet) (c : ℕ) :=
  ∃ i : Fin 7, i.val + 1 ∈ keys m ∧ u.cents i = c

theorem sounding_iff (u : Tuning 7) (m : Pathet) (i : Fin 7) :
    sounding u m (u.cents i) ↔ i.val + 1 ∈ keys m := by
  have h : StrictMono u.cents := fun _ _ hij ↦ u.ordered _ _ hij
  constructor
  · rintro ⟨j,hj,e⟩
    rwa [h.injective e] at hj
  · exact fun hi ↦ ⟨i,hi,rfl⟩

theorem tuned_example : sounding pelog .barang 1098 ∧ ¬ sounding pelog .nem 1098 ∧
    sounding pelog .nem 0 ∧ ¬ sounding pelog .barang 0 := by
  change sounding pelog .barang (pelog.cents 6) ∧ ¬ sounding pelog .nem (pelog.cents 6) ∧
    sounding pelog .nem (pelog.cents 0) ∧ ¬ sounding pelog .barang (pelog.cents 0)
  simp only [sounding_iff]
  decide

theorem gong_boundary (edges : Finset ℕ) (k i r : ℕ) (hr : r < k) :
    i * k + r ∈ edges.image (· * k) ↔ i ∈ edges ∧ r = 0 := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    have hk : 0 < k := Nat.zero_lt_of_lt hr
    have hi : j = i := by
      rcases lt_trichotomy j i with h | h | h
      · have hlt := Nat.mul_lt_mul_of_pos_right h hk
        omega
      · exact h
      · have hle := Nat.mul_le_mul_right k (show i + 1 ≤ j from h)
        rw [Nat.succ_mul] at hle
        omega
    subst j
    exact ⟨hj, by omega⟩
  · rintro ⟨hi,rfl⟩
    simpa using Finset.mem_image_of_mem (fun j ↦ j * k) hi

theorem swap_delay (p : Pattern n) (a b : ZMod n) :
    rotate b (rotate a p) = p ↔ a + b ∈ stabilizer p := by
  rw [rotate_add]
  simp [stabilizer]

theorem joint_phase (p q : Pattern n) (a b : ZMod n) :
    (rotate a p, rotate a q) = (rotate b p, rotate b q) ↔
    a - b ∈ stabilizer p ∩ stabilizer q := by
  rw [Prod.mk.injEq, phase, phase, Finset.mem_inter]

theorem aka_entry :
    rotate 5 ({1,2,3,4,5,6} : Pattern 12) = {6,7,8,9,10,11} ∧
    rotate 5 ({6,7,8,9,10,11} : Pattern 12) ≠ {1,2,3,4,5,6} ∧
    rotate 7 ({6,7,8,9,10,11} : Pattern 12) = {1,2,3,4,5,6} := by decide +kernel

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
    exact (by decide : true ≠ false) (h x true false hx hy)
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

theorem kinit_exchange (table : Kinit → Fin 5 ↪ ℤ) (m : Kinit) (t d : ℤ) (i j : Fin 5) :
    (pitchesAt table m (t+d) i, pitchesAt table m (t+d) j) =
      (pitchesAt table m t j + d, pitchesAt table m t i + d) ↔ i = j := by
  obtain ⟨hinj,hs⟩ := kinit_shift table m t d
  rw [hs i, hs j, Prod.mk.injEq]
  exact ⟨fun h ↦ hinj (add_right_cancel h.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩

end Musiclib.Syntax.Traditions.Ensembles

namespace Musiclib.Syntax.Traditions.WestAfrica
open Pulse
open Musiclib.Meter

def layers (b : ZMod 12) (a c : ℤ) : List Grid :=
  [⟨12, b.val, by decide⟩, ⟨3, a, by decide⟩, ⟨2, c, by decide⟩]

theorem joint_bell (a c : ℤ) :
    (∃ t, ∃ b ∈ bell, Joint (layers b a c) t) ↔
    ∃ b ∈ bell, ∀ g ∈ layers b a c, ∀ h ∈ layers b a c, compatible g h = true := by
  constructor
  · rintro ⟨t,b,hb,ht⟩
    exact ⟨b,hb,(joint_iff _).mp ⟨t,ht⟩⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨t,ht⟩ := (joint_iff _).mpr h
    exact ⟨t,b,hb,ht⟩

theorem joint_bell_iff (b : ZMod 12) (a c : ℤ) :
    (∃ t, Joint (layers b a c) t) ↔ 3 ∣ (b.val : ℤ) - a ∧ 2 ∣ (b.val : ℤ) - c := by
  simp only [layers, Joint, List.forall_mem_cons, Grid.Hit, Nat.cast_ofNat]
  constructor
  · rintro ⟨t,hb,ha,hc,_⟩
    omega
  · exact fun ⟨ha,hc⟩ ↦ ⟨b.val, by simp, ha, hc, by simp⟩

theorem bell_phases (b : ZMod 12) :
    (b ∈ bell ∧ ∃ t, Joint (layers b 0 0) t) ↔ b = 0 := by
  rw [joint_bell_iff]
  revert b
  decide +kernel

theorem shifted_bell : (5 : ZMod 12) ∈ bell ∧ (∃ t, Joint (layers 5 2 1) t) ∧
    ¬ ∃ t, Joint (layers 5 2 0) t := by
  rw [joint_bell_iff, joint_bell_iff]
  decide +kernel

theorem phase_unique {n : ℕ} [NeZero n] (p : Pattern n) (allowed : Finset (ZMod n))
    (h : ∀ a ∈ allowed, ∀ b ∈ allowed, a - b ∈ Ensembles.stabilizer p → a = b) :
    (allowed.image fun d ↦ rotate d p).card = allowed.card :=
  Ensembles.unique_finite p allowed h

end Musiclib.Syntax.Traditions.WestAfrica
