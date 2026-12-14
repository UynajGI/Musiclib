import Syntax.Traditions.WaiataDavies

namespace Musiclib.Syntax.Traditions.OralOrnaments
open Oral WaiataDavies

inductive Fold (r : ℤ) : List ℤ → List ℕ → List ℤ → List ℕ → Prop where
  | nil : Fold r [] [] [] []
  | keep {xs ds ys es} (p : ℤ) (d : ℕ) : Fold r xs ds ys es →
      Fold r (p :: xs) (d :: ds) (p :: ys) (d :: es)
  | turn {xs ds ys es x a b c} : (x = r + 1 ∨ x = r - 1) → 0 < a → 0 < b → 0 < c →
      Fold r xs ds ys es →
      Fold r (r :: x :: r :: xs) (a :: b :: c :: ds) (r :: ys) ((a + b + c) :: es)

variable {r : ℤ} {xs ys : List ℤ} {ds es : List ℕ}

theorem Fold.profile (h : Fold r xs ds ys es) :
    ys.Sublist xs ∧ ds.sum = es.sum ∧ xs.head? = ys.head? ∧ xs.getLast? = ys.getLast? := by
  induction h with
  | nil => exact ⟨.refl _, rfl, rfl, rfl⟩
  | @keep xs ds ys es p d _ ih =>
    refine ⟨.cons_cons _ ih.1, by simp [ih.2.1], rfl, ?_⟩
    change ([p] ++ xs).getLast? = ([p] ++ ys).getLast?
    simp only [List.getLast?_append, ih.2.2.2]
  | @turn xs ds ys es x a b c _ _ _ _ _ ih =>
    refine ⟨.cons_cons _ (.cons _ (.cons _ ih.1)), by simp [ih.2.1, add_assoc], rfl, ?_⟩
    change ([r, x, r] ++ xs).getLast? = ([r] ++ ys).getLast?
    rw [List.getLast?_append, List.getLast?_append, ih.2.2.2]
    rfl

theorem turn_iff (r x : ℤ) (a b c n : ℕ) :
    Fold r [r,x,r] [a,b,c] [r] [n] ↔
      (x = r + 1 ∨ x = r - 1) ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = n := by
  constructor
  · intro h
    cases h with
    | keep _ _ rest => cases rest
    | turn adj ha hb hc _ => exact ⟨adj, ha, hb, hc, rfl⟩
  · rintro ⟨adj, ha, hb, hc, rfl⟩
    exact .turn adj ha hb hc .nil

theorem insertion_iff (r x : ℤ) (n : ℕ) :
    (∃ a b c, Fold r [r,x,r] [a,b,c] [r] [n]) ↔
      (x = r + 1 ∨ x = r - 1) ∧ 3 ≤ n := by
  simp only [turn_iff]
  constructor
  · rintro ⟨a,b,c,adj,ha,hb,hc,eq⟩
    exact ⟨adj, by omega⟩
  · rintro ⟨adj,hn⟩
    exact ⟨1, 1, n - 2, adj, by decide, by decide, by omega, by omega⟩

inductive Groups (r : ℤ) : List Syllable → List (List ℕ) → List Syllable →
    List (List ℕ) → Prop where
  | nil : Groups r [] [] [] []
  | cons {x y : Syllable} {d e us vs as bs} : x.text = y.text →
      Fold r x.notes d y.notes e → Groups r us as vs bs →
      Groups r (x :: us) (d :: as) (y :: vs) (e :: bs)

abbrev Reduces (r : ℤ) (p q : Line) := Groups r p.lyrics p.ticks q.lyrics q.ticks

variable {us vs : List Syllable} {as bs : List (List ℕ)}

theorem Groups.boundaries (h : Groups r us as vs bs) :
    us.map Syllable.text = vs.map Syllable.text ∧ as.map List.sum = bs.map List.sum ∧
    as.flatten.sum = bs.flatten.sum := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons text fold _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_append, text, fold.profile.2.1,
      ih.1, ih.2.1, ih.2.2, and_self]

theorem Groups.skeleton (h : Groups r us as vs bs) :
    List.Forall₂ (fun x y ↦ y.notes.Sublist x.notes ∧ x.onset = y.onset ∧
      x.notes.getLast? = y.notes.getLast?) us vs := by
  induction h with
  | nil => exact .nil
  | cons _ fold _ ih =>
    obtain ⟨sub, _, onset, last⟩ := fold.profile
    exact .cons ⟨sub, Option.some.inj onset, last⟩ ih

theorem Groups.ending (h : Groups r us as vs bs) :
    (us.flatMap Syllable.notes).getLast? = (vs.flatMap Syllable.notes).getLast? := by
  induction h with
  | nil => rfl
  | cons _ fold _ ih => simp only [List.flatMap_cons, List.getLast?_append, ih, fold.profile.2.2.2]

theorem Reduces.cuts {p q : Line} (h : Reduces r p q) (i : ℕ) :
    ((p.ticks.take i).map List.sum).sum = ((q.ticks.take i).map List.sum).sum := by
  rw [List.map_take, List.map_take, h.boundaries.2.1]

def translateSyllable (d : ℤ) (x : Syllable) : Syllable :=
  { x with onset := x.onset + d, continuation := x.continuation.map (· + d) }

def translateLine (d : ℤ) (p : Line) : Line :=
  ⟨p.lyrics.map (translateSyllable d), p.ticks, by
    simpa [translateSyllable, Syllable.notes, List.map_map, Function.comp_def] using p.aligned,
    p.positive⟩

@[simp] theorem translateSyllable_notes (d : ℤ) (x : Syllable) :
    (translateSyllable d x).notes = x.notes.map (· + d) := by
  simp [translateSyllable, Syllable.notes]

theorem Fold.translate (d : ℤ) (h : Fold r xs ds ys es) :
    Fold (r + d) (xs.map (· + d)) ds (ys.map (· + d)) es := by
  induction h with
  | nil => exact .nil
  | @keep xs ds ys es p n _ ih =>
    simpa only [List.map_cons] using Fold.keep (p + d) n ih
  | @turn xs ds ys es x a b c adjacent ha hb hc _ ih =>
    have adjacent' : x + d = (r + d) + 1 ∨ x + d = (r + d) - 1 := by omega
    simpa only [List.map_cons] using
      (Fold.turn (r := r + d) adjacent' ha hb hc ih)

theorem Groups.translate (d : ℤ) (h : Groups r us as vs bs) :
    Groups (r + d) (us.map (translateSyllable d)) as (vs.map (translateSyllable d)) bs := by
  induction h with
  | nil => exact .nil
  | cons text fold _ ih => exact .cons text (Fold.translate d fold) ih

theorem Reduces.translate (d : ℤ) {p q : Line} (h : Reduces r p q) :
    Reduces (r + d) (translateLine d p) (translateLine d q) := by
  change Groups r p.lyrics p.ticks q.lyrics q.ticks at h
  exact Groups.translate d h

theorem translateLine_cancel (d : ℤ) (p : Line) :
    translateLine (-d) (translateLine d p) = p := by
  cases p with
  | mk lyrics ticks aligned positive =>
    simp [translateLine, translateSyllable, List.map_map, Function.comp_def, add_assoc]

theorem Reduces.translate_iff (d : ℤ) {p q : Line} :
    Reduces (r + d) (translateLine d p) (translateLine d q) ↔ Reduces r p q := by
  constructor
  · intro h
    have h' := Reduces.translate (-d) h
    simpa [translateLine_cancel, add_assoc] using h'
  · exact Reduces.translate d

namespace Example

def embellished : Line :=
  ⟨[⟨"Te",0,[1,0]⟩,⟨"ra",0,[]⟩,⟨"te",0,[1]⟩], [[1,1,2],[4],[6,2]], rfl, by decide⟩

theorem opening_turn : Reduces 0 embellished first := by
  unfold Reduces embellished first
  exact .cons rfl (.turn (.inl rfl) (by decide) (by decide) (by decide) .nil)
    (.cons rfl (.keep _ _ .nil) (.cons rfl (.keep _ _ (.keep _ _ .nil)) .nil))

def split : Line :=
  ⟨[⟨"Te",0,[1]⟩,⟨"ra",0,[0]⟩,⟨"te",0,[1]⟩], [[1,1],[2,4],[6,2]], rfl, by decide⟩

theorem across_boundary :
    split.lyrics.flatMap Syllable.notes = embellished.lyrics.flatMap Syllable.notes ∧
    split.ticks.flatten = embellished.ticks.flatten ∧ ¬ Reduces 0 split first := by
  refine ⟨rfl, rfl, fun h ↦ ?_⟩
  exact (by decide : split.ticks.map List.sum ≠ first.ticks.map List.sum) h.boundaries.2.1

def truncated : Line :=
  ⟨[⟨"Te",0,[]⟩,⟨"ra",0,[]⟩,⟨"te",0,[]⟩], [[4],[4],[8]], rfl, by decide⟩

theorem terminal_auxiliary :
    first.ticks.map List.sum = truncated.ticks.map List.sum ∧ ¬ Reduces 0 first truncated := by
  refine ⟨rfl, fun h ↦ ?_⟩
  exact (by decide : (some (1 : ℤ)) ≠ some 0) h.ending

end Example
end Musiclib.Syntax.Traditions.OralOrnaments
