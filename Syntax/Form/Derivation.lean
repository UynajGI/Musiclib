import Syntax.Phrase.Coverage
import Syntax.Phrase.Functions
import Core.Repeats

namespace Musiclib.Syntax.Phrase.Form
open Musiclib.Core

inductive Role where
  | theme | contrast | reprise | transition | variation | tutti | solo
  deriving DecidableEq

inductive Plan where
  | leaf (role : Role) (p : Passage)
  | join (overlap : ℕ) (left right : Plan)
  | twice (body : Plan)

structure Occurrence where
  source : Coverage.Origin
  passes : List Repeats.Pass
  deriving DecidableEq

abbrev Book := Coverage.Origin → Option (Event × Event)

def Occurrence.enter (p : Repeats.Pass) (x : Occurrence) : Occurrence :=
  ⟨x.source, p :: x.passes⟩

def Occurrence.exit (x : Occurrence) : Occurrence := ⟨x.source, x.passes.tail⟩

def frames (p : Passage) := p.upper.events.zip p.bass.events

def Plan.width : Plan → ℕ
  | .leaf _ p => (frames p).length
  | .join k l r => l.width - k + r.width
  | .twice b => b.width + b.width

def readings (xs : List Occurrence) : List Occurrence :=
  xs.map (Occurrence.enter .first) ++ xs.map (Occurrence.enter .second)

inductive Derives (book : Book) : Plan → List Occurrence → Prop where
  | leaf {p : Passage} {role : Role} {xs : List Occurrence} :
      p.aligned = true → (∀ x ∈ xs, x.passes = []) →
      xs.map (fun x ↦ book x.source) = (frames p).map some → Derives book (.leaf role p) xs
  | join {l r : Plan} {a shared b : List Occurrence} {k : ℕ} :
      k < l.width → k < r.width → shared.length = k →
      Derives book l (a ++ shared) → Derives book r (shared ++ b) →
      Derives book (.join k l r) (a ++ shared ++ b)
  | twice {p : Plan} {xs : List Occurrence} :
      Derives book p xs → Derives book (.twice p) (readings xs)

def covers (book : Book) : Plan → List Occurrence → Bool
  | .leaf _ p, xs => p.aligned && xs.all (fun x ↦ x.passes.isEmpty) &&
      xs.map (fun x ↦ book x.source) == (frames p).map some
  | .join k l r, xs =>
      decide (k < l.width ∧ k < r.width ∧ xs.length = l.width - k + r.width) &&
      covers book l (xs.take l.width) && covers book r (xs.drop (l.width - k))
  | .twice p, xs =>
      let body := (xs.take p.width).map Occurrence.exit
      covers book p body && xs.take p.width == body.map (Occurrence.enter .first) &&
        xs.drop p.width == body.map (Occurrence.enter .second)

theorem Derives.length {book : Book} {p : Plan} {xs : List Occurrence}
    (h : Derives book p xs) : xs.length = p.width := by
  induction h with
  | leaf _ _ eq => simpa [Plan.width] using congrArg List.length eq
  | join _ _ _ _ _ hl hr =>
    simp only [Plan.width, List.length_append] at hl hr ⊢
    omega
  | twice _ ih => simp [readings, Plan.width, ih]

theorem Derives.cover {book : Book} {p : Plan} {xs : List Occurrence}
    (h : Derives book p xs) : covers book p xs = true := by
  induction h with
  | leaf ha he hm =>
    simp [covers, ha, hm]
    exact he
  | @join l r a shared b k hl hr hk h₁ h₂ ih₁ ih₂ =>
    have len := (Derives.join hl hr hk h₁ h₂).length
    have la : a.length = l.width - k := by
      have eq := h₁.length
      rw [List.length_append, hk] at eq
      omega
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hl, hr, len⟩, ?_⟩, ?_⟩
    · rw [List.take_left' h₁.length]
      exact ih₁
    · rw [List.append_assoc, List.drop_left' la]
      exact ih₂
  | @twice p xs h ih =>
    have len : (xs.map (Occurrence.enter .first)).length = p.width := by
      rw [List.length_map, h.length]
    simp only [covers, readings, List.take_left' len, List.drop_left' len]
    simpa [Occurrence.exit, Occurrence.enter, Function.comp_def] using ih

private theorem split_at {α : Type} (xs : List α) (i j : ℕ) (hi : i ≤ j)
    (hj : j ≤ xs.length) :
    xs.take i ++ (xs.drop i).take (j - i) = xs.take j ∧
    ((xs.drop i).take (j - i)).length = j - i := by
  have hm : ((xs.drop i).take (j - i)).length = j - i := by
    rw [List.length_take, List.length_drop]
    omega
  have eq : (xs.take i ++ (xs.drop i).take (j - i)).length = j := by
    rw [List.length_append, List.length_take, hm]
    omega
  have all := List.take_left' (l₂ := (xs.drop i).drop (j - i)) eq
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop] at all
  exact ⟨all.symm, hm⟩

theorem of_cover (book : Book) (p : Plan) (xs : List Occurrence)
    (h : covers book p xs = true) : Derives book p xs := by
  induction p generalizing xs with
  | leaf role p =>
    simp [covers] at h
    exact .leaf h.1.1 h.1.2 h.2
  | join k l r ih₁ ih₂ =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hl, hr, len⟩, a⟩, b⟩ := h
    obtain ⟨take, size⟩ := split_at xs (l.width - k) l.width (by omega) (by omega)
    have sub : l.width - (l.width - k) = k := by omega
    rw [sub] at take size
    rw [← take] at a
    have right := ih₂ _ b
    rw [← List.take_append_drop k (xs.drop (l.width - k))] at right
    have whole := Derives.join hl hr size (ih₁ _ a) right
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop] at whole
    exact whole
  | twice p ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
    have both := Derives.twice (ih _ h.1.1)
    rw [readings, ← h.1.2, ← h.2, List.take_append_drop] at both
    exact both

theorem coverage_iff (book : Book) (p : Plan) (xs : List Occurrence) :
    covers book p xs = true ↔ Derives book p xs := ⟨of_cover book p xs, Derives.cover⟩

theorem repeated_source {book : Book} {p : Plan} {xs : List Occurrence}
    (h : covers book (.twice p) xs = true) :
    (xs.take p.width).map Occurrence.source = (xs.drop p.width).map Occurrence.source := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2, h.2]
  simp [Function.comp_def, Occurrence.enter]

namespace Example

private def pair (u b : Letter) : Event × Event := (.note ⟨u,0,4⟩ 1, .note ⟨b,0,3⟩ 1)
private def phrase (xs : List (Event × Event)) : Passage := ⟨⟨xs.map Prod.fst⟩, ⟨xs.map Prod.snd⟩⟩
private def score : Book := fun x ↦ [pair .D .G, pair .C .C, pair .E .C][x.column]?
private def atBar (i : ℕ) : Occurrence := ⟨⟨"DCE",1,i⟩, []⟩

theorem overlap_and_repeat :
    let a := Plan.leaf .theme (phrase [pair .D .G, pair .C .C])
    let b := Plan.leaf .contrast (phrase [pair .C .C, pair .E .C])
    let xs := [atBar 0, atBar 1, atBar 2]
    covers score (.join 1 a b) xs = true ∧ covers score (.join 0 a b) xs = false ∧
    covers score (.twice (.join 1 a b)) (readings xs) = true ∧
    covers score (.twice (.join 1 a b)) (xs ++ xs) = false ∧
    covers score (.twice (.twice a)) (readings (readings [atBar 0, atBar 1])) = true := by
  decide +kernel

end Example
end Musiclib.Syntax.Phrase.Form
