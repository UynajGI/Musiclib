import Syntax.EastAsia.Practice

namespace Musiclib.Syntax.EastAsia.GongcheQin
open Musiclib.Math.Tuning

structure Context where
  reference : ℤ
  register : ℤ
  ratio : ℤ → Ratio
  tuning : Qin.Tuning
  previous : Option Qin.Sign
  move : Qin.Move
  aliases : Char → List Char
  readings : Char → List ℤ

abbrev Entry := Char × List Qin.Sign
abbrev Reading := Char → Char × ℤ

def loans (c : Context) (x : Char) : List (Char × ℤ) :=
  (c.aliases x).flatMap fun y ↦ (c.readings y).map fun p ↦ (y,p)

theorem loans_iff (c : Context) (x y : Char) (p : ℤ) :
    (y,p) ∈ loans c x ↔ y ∈ c.aliases x ∧ p ∈ c.readings y := by
  simp [loans]

theorem pitches_iff (c : Context) (x : Char) (p : ℤ) :
    (∃ y, (y,p) ∈ loans c x) ↔ p ∈ Gongche.candidates c.aliases c.readings x := by
  simp only [loans_iff, Gongche.candidate_iff]

def tables (c : Context) : List Entry → List Reading
  | [] => [fun x ↦ (x,0)]
  | (x,_) :: xs => (tables c xs).flatMap fun f ↦
      (loans c x).map fun v y ↦ if y = x then v else f y

def Valid (c : Context) (xs : List Entry) (f : Reading) :=
  ∀ a ∈ xs, (f a.1).1 ∈ c.aliases a.1 ∧ (f a.1).2 ∈ c.readings (f a.1).1

theorem valid_table {c : Context} {xs : List Entry} {f : Reading} (h : f ∈ tables c xs) :
    Valid c xs f := by
  induction xs generalizing f with
  | nil => simp [Valid]
  | cons a xs ih =>
    obtain ⟨x, ss⟩ := a
    rw [tables, List.mem_flatMap] at h
    obtain ⟨g, hg, hv⟩ := h
    obtain ⟨⟨y, p⟩, hy, rfl⟩ := List.mem_map.mp hv
    intro b hb
    by_cases e : b.1 = x
    · simpa [e] using (loans_iff _ _ _ _).mp hy
    have hbxs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (fun eq ↦ e (congrArg Prod.fst eq))
    simpa [e] using ih hg b hbxs

theorem table_complete {c : Context} {xs : List Entry} {f : Reading} (h : Valid c xs f) :
    ∃ g ∈ tables c xs, ∀ a ∈ xs, g a.1 = f a.1 := by
  induction xs with
  | nil => exact ⟨_, List.mem_singleton_self _, by simp⟩
  | cons a xs ih =>
    obtain ⟨x, ss⟩ := a
    obtain ⟨g, hg, he⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    have hx : f x ∈ loans c x := (loans_iff c x _ _).mpr (h (x, ss) (by simp))
    rw [tables]
    refine ⟨fun y ↦ if y = x then f x else g y, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨f x, hx, rfl⟩⟩
    intro b hb
    by_cases e : b.1 = x
    · simp [e]
    have hbxs : b ∈ xs := (List.mem_cons.mp hb).resolve_left (fun eq ↦ e (congrArg Prod.fst eq))
    simp [e, he b hbxs]

def score (c : Context) (f : Reading) (xs : List Entry) :=
  xs.map fun a ↦ ((c.ratio (c.reference + 12 * c.register + (f a.1).2)).val, a.2)

def solutions (c : Context) (xs : List Entry) :=
  (tables c xs).flatMap fun f ↦ Qin.fingerings c.tuning c.move c.previous (score c f xs)

theorem solutions_iff (c : Context) (xs : List Entry) (ss : List Qin.Sign) :
    ss ∈ solutions c xs ↔ ∃ f, Valid c xs f ∧
      Qin.Plays c.tuning c.move c.previous (score c f xs) ss := by
  simp only [solutions, List.mem_flatMap, Qin.fingerings_iff]
  constructor
  · rintro ⟨f, hf, hp⟩
    exact ⟨f, valid_table hf, hp⟩
  · rintro ⟨f, hf, hp⟩
    obtain ⟨g, hg, he⟩ := table_complete hf
    have eq : score c g xs = score c f xs := List.map_congr_left fun a ha ↦ by rw [he a ha]
    exact ⟨g, hg, eq.symm ▸ hp⟩

theorem loan_conflict :
    let x := '乙'
    let a : Qin.Sign := ⟨0,.loose,.index,.inward⟩
    let b : Qin.Sign := ⟨5,.loose,.index,.inward⟩
    let c : Context := ⟨0,0,fun i ↦ if i = -1 then 1 else ⟨2, by norm_num⟩,
      Qin.zheng,none,fun _ _ ↦ true,fun _ ↦ ['一','乙'],fun y ↦ (Gongche.offset .kunqu y).toList⟩
    loans c x = [('一',-1),('乙',11)] ∧
    [a] ∈ solutions c [(x,[a])] ∧ [b] ∈ solutions c [(x,[b])] ∧
      solutions c [(x,[a]),(x,[b])] = [] := by
  decide +kernel

end Musiclib.Syntax.EastAsia.GongcheQin
