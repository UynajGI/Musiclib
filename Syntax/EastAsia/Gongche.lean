import Core.Pitch

namespace Musiclib.Syntax.EastAsia.Gongche
open Musiclib.Core

inductive Reading where
  | kunqu | yuequ
  deriving DecidableEq

def offset : Reading → Char → Option ℤ
  | _, '合' => some (-5)
  | .kunqu, '四' | .kunqu, '士' | .yuequ, '士' => some (-3)
  | .kunqu, '一' | .yuequ, '乙' => some (-1)
  | _, '上' => some 0
  | _, '尺' => some 2
  | _, '工' => some 4
  | .kunqu, '凡' | .yuequ, '反' => some 5
  | _, '六' => some 7
  | _, '五' => some 9
  | .kunqu, '乙' => some 11
  | .yuequ, '生' => some 12
  | _, _ => none

def readLine (r : Reading) (shang : ℤ) : List Char → Option (List ℤ)
  | [] => some []
  | c :: cs => do
    let d ← offset r c
    let tail ← readLine r shang cs
    pure ((shang + d) :: tail)

def classes (r : Reading) (shang : SpelledPitch) (xs : List Char) : Option (List PitchClass12) :=
  (readLine r shang.chromatic xs).map fun line ↦
    line.map fun (p : ℤ) ↦ (p : PitchClass12)

theorem readLine_transpose (r : Reading) (s t : ℤ) (xs : List Char) :
    readLine r (t + s) xs = (readLine r s xs).map (List.map fun p ↦ t + p) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [readLine, readLine, ih]
    cases offset r c <;> cases readLine r s cs <;> simp [add_assoc]

theorem reject_unknown (r : Reading) (s : ℤ) (xs ys : List Char) (c : Char)
    (h : offset r c = none) : readLine r s (xs ++ c :: ys) = none := by
  induction xs with
  | nil => simp [readLine, h]
  | cons x xs ih => cases hx : offset r x <;> simp [readLine, hx, ih]

private theorem shared_offset {c : Char} {k y : ℤ}
    (hk : offset .kunqu c = some k) (hy : offset .yuequ c = some y) :
    (k : PitchClass12) = (y : PitchClass12) ∧ (k = y ↔ '乙' ≠ c) := by
  generalize hr : Reading.kunqu = r at hk
  unfold offset at hk
  split at hk <;> simp [offset] at hr hk hy <;> subst k <;> subst y <;> decide +kernel

private theorem readLine_cons {r : Reading} {s : ℤ} {c : Char} {cs : List Char} {ps : List ℤ} :
    readLine r s (c :: cs) = some ps ↔
      ∃ d tail, offset r c = some d ∧ readLine r s cs = some tail ∧ (s + d) :: tail = ps := by
  cases hd : offset r c <;> cases ht : readLine r s cs <;> simp [readLine, hd, ht]

theorem shared_readings {s : ℤ} {xs : List Char} {k y : List ℤ}
    (hk : readLine .kunqu s xs = some k) (hy : readLine .yuequ s xs = some y) :
    k.map (fun (p : ℤ) ↦ (p : PitchClass12)) =
      y.map (fun (p : ℤ) ↦ (p : PitchClass12)) ∧
      (k = y ↔ '乙' ∉ xs) := by
  induction xs generalizing k y with
  | nil =>
    simp [readLine] at hk hy
    subst k
    subst y
    simp
  | cons c cs ih =>
    obtain ⟨dk, tk, hdk, htk, rfl⟩ := readLine_cons.mp hk
    obtain ⟨dy, ty, hdy, hty, rfl⟩ := readLine_cons.mp hy
    obtain ⟨headClass, headEq⟩ := shared_offset hdk hdy
    obtain ⟨tailClass, tailEq⟩ := ih htk hty
    have same : s + dk = s + dy ↔ '乙' ≠ c :=
      ⟨fun h ↦ headEq.mp (add_left_cancel h), fun h ↦ congrArg (s + ·) (headEq.mpr h)⟩
    constructor
    · simp only [List.map_cons, Int.cast_add, headClass, tailClass]
    · simp only [List.cons.injEq, same, tailEq, List.mem_cons, not_or]

theorem shift_iff {a b : Reading} {s : ℤ} {xs : List Char} {k y : List ℤ}
    (hk : readLine a s xs = some k) (hy : readLine b s xs = some y) (t : ℤ) :
    k.map (fun p ↦ t + p) = y ↔
      ∀ c ∈ xs, ∀ u v, offset a c = some u → offset b c = some v → v - u = t := by
  induction xs generalizing k y with
  | nil => simp [readLine] at hk hy; simp [hk, hy]
  | cons c cs ih =>
    obtain ⟨dk, tk, hdk, htk, rfl⟩ := readLine_cons.mp hk
    obtain ⟨dy, ty, hdy, hty, rfl⟩ := readLine_cons.mp hy
    rw [List.map_cons, List.cons.injEq, ih htk hty, List.forall_mem_cons]
    simp only [hdk, hdy, Option.some.injEq]
    apply and_congr_left
    intro _
    exact ⟨by intro _ _ _ _ _; omega, fun h ↦ by have := h dk dy rfl rfl; omega⟩

theorem shared_shift {s : ℤ} {xs : List Char} {k y : List ℤ}
    (hk : readLine .kunqu s xs = some k) (hy : readLine .yuequ s xs = some y) (t : ℤ) :
    k.map (fun p ↦ t + p) = y ↔ ∀ c ∈ xs, t = if c = '乙' then -12 else 0 := by
  induction xs generalizing k y with
  | nil => simp [readLine] at hk hy; simp [hk, hy]
  | cons c cs ih =>
    obtain ⟨dk, tk, hdk, htk, rfl⟩ := readLine_cons.mp hk
    obtain ⟨dy, ty, hdy, hty, rfl⟩ := readLine_cons.mp hy
    rw [List.map_cons, List.cons.injEq, ih htk hty, List.forall_mem_cons]
    by_cases he : c = '乙'
    · subst c
      simp [offset] at hdk hdy
      simp [← hdk, ← hdy]
      omega
    · have eq := (shared_offset hdk hdy).2.mpr (Ne.symm he)
      simp [he, eq]

theorem uniform_iff {s : ℤ} {xs : List Char} {k y : List ℤ}
    (hk : readLine .kunqu s xs = some k) (hy : readLine .yuequ s xs = some y) :
    (∃ t : ℤ, k.map (fun p ↦ t + p) = y) ↔ (∀ c ∈ xs, c = '乙') ∨ '乙' ∉ xs := by
  simp only [shared_shift hk hy]
  constructor
  · rintro ⟨t, h⟩
    by_cases he : '乙' ∈ xs
    · left
      intro c hc
      by_contra ne
      have ht := h '乙' he
      have hx := h c hc
      simp [ne] at ht hx
      omega
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨-12, fun c hc ↦ by rw [ite_eq_left (h c hc)]⟩
    · exact ⟨0, fun c hc ↦ by rw [ite_eq_right (show c ≠ '乙' by rintro rfl; contradiction)]⟩

theorem shared_classes {shang : SpelledPitch} {xs : List Char} {k y : List ℤ}
    (hk : readLine .kunqu shang.chromatic xs = some k)
    (hy : readLine .yuequ shang.chromatic xs = some y) :
    classes .kunqu shang xs = classes .yuequ shang xs := by
  rw [classes, classes, hk, hy]
  exact congrArg some (shared_readings hk hy).1

theorem zaoluopao :
    readLine .kunqu 62 ['工', '工'] = some [66, 66] ∧
    readLine .kunqu 62 ['合', '四'] = some [57, 59] ∧
    readLine .kunqu 62 ['合', '四'] ≠ readLine .kunqu 62 ['工', '工'] := by decide

theorem regional_readings :
    readLine .yuequ 60 ['乙', '上', '反'] = some [59, 60, 65] ∧
    readLine .kunqu 60 ['乙', '上', '凡'] = some [71, 60, 65] ∧
    classes .kunqu ⟨.C, 0, 4⟩ ['乙'] = classes .yuequ ⟨.C, 0, 4⟩ ['乙'] ∧
    readLine .yuequ 60 ['上', '凡'] = none := by decide +kernel

end Musiclib.Syntax.EastAsia.Gongche
