import Math.Rhythm.Clique
import Math.Rhythm.Dilation

/-! # Translating cyclic difference constraints into a finite clique certificate -/

namespace Musiclib.Math.Rhythm.Vuza.Search

open Finset

/-- The bit at vertex `x` tests whether the difference from `i` is allowed. -/
def row (n differences i : ℕ) : ℕ := (differences <<< i) ||| (differences >>> (n-i))

/-- The mask contains the residues of all nonzero differences of the set. -/
def Allowed {n : ℕ} (A : Finset (ZMod n)) (differences : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x-y).val ∈ vertices differences

variable {n : ℕ} [NeZero n]

private theorem mem_row {x y : ZMod n} {D : ℕ} (h : (x-y).val ∈ vertices D) :
    x.val ∈ vertices (row n D y.val) := by
  simp only [mem_vertices, row, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  by_cases hh : y.val ≤ x.val
  · exact Or.inl ⟨hh, ZMod.val_sub hh ▸ h⟩
  right
  have hx := x.val_lt
  have hy := y.val_lt
  have heq : x-y = (↑(n-y.val + x.val) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_sub hy.le]; simp; abel
  rwa [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n-y.val+x.val < n)] at h

private def coords (A : Finset (ZMod n)) (a : ZMod n) : Finset ℕ :=
  A.image (fun x => (x-a).val)

private theorem mem_coords {A : Finset (ZMod n)} (a x : ZMod n) :
    x.val ∈ coords A a ↔ x+a ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    have hxy := (ZMod.val_injective n) he
    rwa [← hxy, sub_add_cancel]
  · intro h; exact mem_image.mpr ⟨x+a, h, by simp⟩

private theorem coords_card (A : Finset (ZMod n)) (a : ZMod n) : (coords A a).card = A.card :=
  card_image_of_injective A ((ZMod.val_injective n).comp (fun _ _ h => sub_left_inj.mp h))

private theorem coords_clique {A : Finset (ZMod n)} {D : ℕ} (ha : Allowed A D) (a : ZMod n) :
    Clique (row n D) (coords A a) := by
  intro x hx y hy hne
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  apply mem_row
  rw [sub_sub_sub_cancel_right]
  exact ha v hv u hu (by rintro rfl; exact hne rfl)

omit [NeZero n] in
private theorem missing_translate {A : Finset (ZMod n)} (ha : Aperiodic A) {t : ZMod n} (ht : t ≠ 0) :
    ∃ a ∈ A, a+t ∉ A := by
  by_contra! h
  have hsub : A.image (·+t) ⊆ A := by
    intro x hx; obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact h y hy
  have he : A.image (·+t) = A := eq_of_subset_of_card_le hsub
    (by rw [card_image_of_injective _ (add_left_injective t)])
  apply ht (ha t ?_)
  intro x
  constructor
  · intro hx; rw [← he] at hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    exact add_right_cancel he ▸ hy
  · exact h x

/-- An actual nonzero period of the mask on a cycle, checked on all its slots. -/
def hasPeriod (n m : ℕ) : Bool := (List.range n).any fun t => decide (0<t) &&
  (List.range n).all (fun i => m.testBit ((i+t)%n) == m.testBit i)

private theorem periodic_coords {A : Finset (ZMod n)} (a : ZMod n) {m : ℕ} (he : vertices m = coords A a)
    (h : hasPeriod n m) : ¬ Aperiodic A := by
  intro ha
  obtain ⟨t,ht,hp⟩ := List.any_eq_true.mp h
  obtain ⟨hpos,hall⟩ := Bool.and_eq_true_iff.mp hp
  have htn := List.mem_range.mp ht
  have htv : (t : ZMod n).val = t := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt htn]
  have htpos : 0 < t := of_decide_eq_true hpos
  have hn : (t : ZMod n) ≠ 0 := by intro hz; simp [hz] at htv; omega
  apply hn (ha t ?_)
  intro x
  have hbits := beq_iff_eq.mp (List.all_eq_true.mp hall (x-a).val (List.mem_range.mpr (x-a).val_lt))
  have hval : (x+t-a).val = ((x-a).val+t)%n := by rw [show x+t-a=(x-a)+t by abel, ZMod.val_add, htv]
  rw [← hval] at hbits
  have hm : (x+t-a).val ∈ vertices m ↔ (x-a).val ∈ vertices m := by simp only [mem_vertices,hbits]
  simpa [he, mem_coords] using hm

/-- Search for a normalized aperiodic factor of the indicated size which misses shift `t`. -/
def checkFactor (n D k t : ℕ) : Bool := decide (0<t ∧ t<n) &&
  search (row n D) (hasPeriod n) n (n+1) (k-1) (bit 0) (without D (bit t))

theorem checkFactor_sound {A : Finset (ZMod n)} {D t : ℕ} (h : checkFactor n D A.card t)
    (hd : Allowed A D) : ¬ Aperiodic A := by
  intro ha
  obtain ⟨hpos,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ht,htn⟩ := of_decide_eq_true hpos
  have htv : (t : ZMod n).val = t := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt htn]
  have hne : (t : ZMod n) ≠ 0 := by intro e; simp [e] at htv; omega
  obtain ⟨a,haA,hmiss⟩ := missing_translate ha hne
  let C := coords A a
  have hc := coords_clique hd a
  have h0 : 0 ∈ C := mem_image.mpr ⟨a,haA,by simp⟩
  have htm : t ∉ C := by
    rw [← htv, mem_coords, add_comm]; exact hmiss
  have hsub : C.erase 0 ⊆ vertices (without D (bit t)) := by
    rw [vertices_without, vertices_bit]
    intro x hx
    obtain ⟨hx0,hx⟩ := mem_erase.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨hd z hz a haA (by rintro rfl; simp at hx0),
      by intro he; apply htm; rwa [← Finset.mem_singleton.mp he]⟩
  obtain ⟨m, hm, hp⟩ := search_sound hs (C.erase 0) (fun x hx y hy => hc x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    hsub (by rw [card_erase_of_mem h0, coords_card])
  apply periodic_coords a (m := m) _ hp ha
  simpa [vertices_bit, singleton_union, insert_erase h0] using hm

end Musiclib.Math.Rhythm.Vuza.Search
