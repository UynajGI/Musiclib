import Math.Rhythm.SmallOrder

/-! # Enumerating all compatible assignments of cyclic difference classes -/

namespace Musiclib.Math.Rhythm.Vuza.Search

open Finset

private def encode : List ℕ → ℕ
  | [] => 0
  | x::xs => bit x ||| encode xs

private theorem mem_encode (xs : List ℕ) (i : ℕ) : i ∈ vertices (encode xs) ↔ i ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih => rw [encode, vertices_or, vertices_bit, mem_union, mem_singleton, ih, List.mem_cons]

private def slots (n : ℕ) := encode ((List.range n).filter (· != 0))

private def divisors (n : ℕ) := (List.range n).filter (fun d => decide (0 < d ∧ d ∣ n))

private def classMask (n d : ℕ) := encode ((List.range n).filter (fun i => i.gcd n == d))

private def unions (n : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | d::ds => let rest := unions n ds; rest ++ rest.map (fun m => m ||| classMask n d)

private def selected (n : ℕ) (use : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | d::ds => let rest := selected n use ds; if use d then rest ||| classMask n d else rest

private theorem selected_mem (n : ℕ) (use : ℕ → Bool) (ds : List ℕ) : selected n use ds ∈ unions n ds := by
  induction ds with
  | nil => simp [selected,unions]
  | cons d ds ih =>
    cases hh : use d <;> simp [selected,unions,hh,ih]
    exact Or.inr ⟨_,ih,rfl⟩

private theorem mem_selected (n : ℕ) (use : ℕ → Bool) (ds : List ℕ) (i : ℕ) :
    i ∈ vertices (selected n use ds) ↔ i < n ∧ i.gcd n ∈ ds ∧ use (i.gcd n) := by
  induction ds with
  | nil => simp [selected]
  | cons d ds ih =>
    simp only [List.mem_cons]
    cases hu : use d <;> simp only [selected, hu, ↓reduceIte, vertices_or, mem_union, ih,
      classMask, mem_encode, List.mem_filter, List.mem_range, beq_iff_eq] <;> grind

private theorem diff_divisor {n : ℕ} [NeZero n] {x y : ZMod n} (h : x ≠ y) :
    (x-y).val.gcd n ∈ divisors n := by
  have hne : (x-y).val ≠ 0 := by simpa [ZMod.val_eq_zero,sub_eq_zero] using h
  simp only [divisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨(Nat.gcd_le_left n (Nat.pos_of_ne_zero hne)).trans_lt (x-y).val_lt,
    Nat.gcd_pos_of_pos_right _ (NeZero.pos n), Nat.gcd_dvd_right _ _⟩

private theorem palette {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B) :
    ∃ D ∈ unions n (divisors n), Allowed A D ∧ Allowed B (without (slots n) D) := by
  classical
  let used (d : ℕ) : Bool := decide (∃ a a' : A, a ≠ a' ∧ (a.val-a'.val).val.gcd n = d)
  refine ⟨selected n used _, selected_mem .., ?_, ?_⟩
  · intro x hx y hy hxy
    exact (mem_selected ..).mpr ⟨(x-y).val_lt, diff_divisor hxy,
      decide_eq_true ⟨⟨x,hx⟩, ⟨y,hy⟩, by simpa using hxy, rfl⟩⟩
  · intro x hx y hy hxy
    rw [vertices_without, mem_sdiff, mem_selected, slots, mem_encode]
    refine ⟨by simp [List.mem_filter, (x-y).val_lt, ZMod.val_eq_zero, sub_eq_zero, hxy], ?_⟩
    rintro ⟨_, _, hu⟩
    obtain ⟨a,a',hne,he⟩ := of_decide_eq_true hu
    exact difference_gcd_ne h a a' ⟨x,hx⟩ ⟨y,hy⟩ hne he

private def sizes (n : ℕ) := (List.range n).filter fun a => decide (1 < a ∧ a ∣ n ∧ 1 < n/a)

def maskList (n : ℕ) := unions n (divisors n)

def casesWith (n : ℕ) (masks : List ℕ) : List (ℕ × ℕ) := masks.flatMap fun D =>
  (sizes n).map (fun a => (D,a))

def casesFor (n : ℕ) := casesWith n (maskList n)

def checkCase (n : ℕ) (c : ℕ × ℕ) (code : ℕ) : Bool :=
  if code % 2 = 0 then checkFactor n c.1 c.2 (code/2)
  else checkFactor n (without (slots n) c.1) (n/c.2) (code/2)

/-- A byte records the factor and the nonzero translation used to normalize it. -/
def verify (n : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | c::cs, hints => checkCase n c (hints%256) && verify n cs (hints/256)

private theorem verify_mem {n hints : ℕ} {cs : List (ℕ × ℕ)} (h : verify n cs hints) {c} (hc : c ∈ cs) :
    ∃ code, checkCase n c code := by
  induction cs generalizing hints with
  | nil => simp at hc
  | cons hd tl ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl | hc := List.mem_cons.mp hc
    · exact ⟨_,ha⟩
    · exact ih hb hc

theorem exclusion_of_cases {n : ℕ} [NeZero n]
    (checked : ∀ c ∈ casesFor n, ∃ code, checkCase n c code) (A B : Finset (ZMod n)) : ¬ IsVuza A B := by
  rintro ⟨ha, hb, ht, hA, hB⟩
  obtain ⟨D,hD,hDA,hDB⟩ := palette ht
  have hm := card_mul ht
  have hdiv : n/A.card = B.card := (congrArg (· / A.card) hm.symm).trans (Nat.mul_div_cancel_left _ (by omega))
  have hsize : A.card ∈ sizes n := by
    have hlt : A.card < n := calc
      A.card = A.card * 1 := (Nat.mul_one _).symm
      _ < A.card * B.card := Nat.mul_lt_mul_of_pos_left hb (by omega)
      _ = n := hm
    simp [sizes, hlt, ha, hdiv, show A.card ∣ n from ⟨_,hm.symm⟩, hb]
  obtain ⟨code,hcheck⟩ := checked (D,A.card) (List.mem_flatMap.mpr ⟨D,hD,List.mem_map.mpr ⟨_,hsize,rfl⟩⟩)
  unfold checkCase at hcheck
  split at hcheck
  · exact checkFactor_sound hcheck hDA hA
  · rw [hdiv] at hcheck; exact checkFactor_sound hcheck hDB hB

/-- Each batch is checked separately to bound the memory used by kernel reduction. -/
structure Batch (n : ℕ) where
  masks : List ℕ
  checked : ∀ c ∈ casesWith n masks, ∃ code, checkCase n c code

def batch (n : ℕ) (masks : List ℕ) (hints : ℕ) (h : verify n (casesWith n masks) hints) : Batch n :=
  ⟨masks, fun _ hc => verify_mem h hc⟩

theorem exclusion_of_batches {n : ℕ} [NeZero n] (bs : List (Batch n))
    (cover : bs.flatMap Batch.masks = maskList n) (A B : Finset (ZMod n)) : ¬ IsVuza A B := by
  apply exclusion_of_cases _ A B
  intro c hc
  obtain ⟨m,hm,hc⟩ := List.mem_flatMap.mp hc
  rw [← cover] at hm
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hm
  exact b.checked c (List.mem_flatMap.mpr ⟨m,hm,hc⟩)

end Musiclib.Math.Rhythm.Vuza.Search
