import Syntax.Instruments.Keyboard
import Syntax.Polyphony.Windows
import Mathlib.Data.List.Nodup

namespace Musiclib.Syntax.Instruments.Keyboard.Melodic
open Musiclib.Syntax.Polyphony.JointChoice.Windows

abbrev Test := ℤ → Rule Finger

def extend (is : List Finger) (f : Finger → List (List Finger)) : List (List Finger) :=
  is.flatMap fun i ↦ (f i).map (i :: ·)

private theorem distinct {is : List Finger} (h : is.Nodup) (f : Finger → List (List Finger))
    (hf : ∀ i, (f i).Nodup) : (extend is f).Nodup := by
  induction is with
  | nil => exact List.nodup_nil
  | cons i is ih =>
    obtain ⟨fresh, hd⟩ := List.nodup_cons.mp h
    rw [extend, List.flatMap_cons, List.nodup_append]
    refine ⟨(hf i).map (fun _ _ e ↦ (List.cons.inj e).2), ih hd, ?_⟩
    intro a ha b hb he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb'
    exact fresh ((List.cons.inj he).1.symm ▸ hj)

private theorem length_extend (is : List Finger) (f : Finger → List (List Finger)) (n : ℕ)
    (h : ∀ i, (f i).length = n) : (extend is f).length = is.length * n := by
  unfold extend
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, h, ih, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

def suffix (test : Test) : List ℤ → Finger → List (List Finger)
  | [], _ => [[]]
  | d :: ds, i => extend ((List.finRange 5).filter (test d i)) (suffix test ds)

def rows (test : Test) (ds : List ℤ) := extend (List.finRange 5) (suffix test ds)

def Follows (test : Test) : List ℤ → Finger → List Finger → Prop
  | [], _, ys => ys = []
  | _ :: _, _, [] => False
  | d :: ds, i, j :: ys => test d i j = true ∧ Follows test ds j ys

theorem mem_suffix (test : Test) (ds : List ℤ) (i : Finger) (ys : List Finger) :
    ys ∈ suffix test ds i ↔ Follows test ds i ys := by
  induction ds generalizing i ys with
  | nil => simp [suffix, Follows]
  | cons d ds ih =>
    cases ys <;> simp [suffix, extend, Follows, List.mem_finRange, ih]

theorem mem_rows (test : Test) (ds : List ℤ) (i : Finger) (ys : List Finger) :
    i :: ys ∈ rows test ds ↔ Follows test ds i ys := by
  simp [rows, extend, List.mem_finRange, mem_suffix]

theorem nodup (test : Test) (ds : List ℤ) : (rows test ds).Nodup := by
  have hs : (List.finRange 5).Nodup := by decide
  apply distinct hs
  induction ds with
  | nil => intro i; simp [suffix]
  | cons d ds ih => exact fun i ↦ distinct (hs.filter (test d i)) _ ih

theorem path (test : Test) (ds : List ℤ) (i : Finger) :
    (∃ ys, i :: ys ∈ rows test ds) ↔ ∃ j, Walk (ds.map test) i j := by
  simp only [mem_rows]
  induction ds generalizing i with
  | nil => exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨[], rfl⟩⟩
  | cons d ds ih =>
    constructor
    · rintro ⟨ys, h⟩
      cases ys with
      | nil => exact False.elim h
      | cons j ys =>
        obtain ⟨k, hk⟩ := (ih j).mp ⟨ys, h.2⟩
        exact ⟨k, j, h.1, hk⟩
    · rintro ⟨k, j, h, hw⟩
      obtain ⟨ys, hy⟩ := (ih j).mpr ⟨k, hw⟩
      exact ⟨j :: ys, h, hy⟩

def changeFinger : Test := fun _ i j ↦ decide (i ≠ j)

theorem unrestricted (ds : List ℤ) : (rows changeFinger ds).length = 5 * 4 ^ ds.length := by
  have count : ∀ i : Finger, ((List.finRange 5).filter fun j ↦ decide (i ≠ j)).length = 4 :=
    by decide
  have card : ∀ i, (suffix changeFinger ds i).length = 4 ^ ds.length := by
    induction ds with
    | nil => intro i; rfl
    | cons d ds ih =>
      intro i
      rw [suffix, length_extend _ _ _ ih, List.length_cons, pow_succ, Nat.mul_comm]
      exact congrArg (fun n ↦ 4 ^ ds.length * n) (count i)
  exact length_extend (List.finRange 5) (suffix changeFinger ds) _ card

def reach : ℕ → ℕ → Option Band
  | 0, 1 => some ⟨-5, 10⟩
  | 0, 2 => some ⟨-4, 12⟩
  | 0, 3 => some ⟨-3, 14⟩
  | 0, 4 => some ⟨-1, 15⟩
  | 1, 2 => some ⟨1, 5⟩
  | 1, 3 => some ⟨1, 7⟩
  | 1, 4 => some ⟨2, 10⟩
  | 2, 3 => some ⟨1, 4⟩
  | 2, 4 => some ⟨1, 7⟩
  | 3, 4 => some ⟨1, 5⟩
  | _, _ => none

def rightHand : Test := fun d i j ↦
  let (a, b, x) := if i < j then (i, j, d) else (j, i, -d)
  (reach a.val b.val).any fun band ↦ decide (band.contains x)

theorem major_triad : (rows changeFinger [4, 3]).length = 80 ∧
    (rows rightHand [4, 3]).length = 24 ∧
    [0, 2, 4] ∈ rows rightHand [4, 3] ∧ [1, 0, 4] ∈ rows rightHand [4, 3] ∧
    [4, 0, 1] ∉ rows rightHand [4, 3] := by
  rw [unrestricted]
  decide +kernel

end Musiclib.Syntax.Instruments.Keyboard.Melodic
