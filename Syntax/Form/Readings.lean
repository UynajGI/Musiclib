import Syntax.Form.Parsing
import Syntax.Phrase.Classical

namespace Musiclib.Syntax.Phrase.Readings
open Musiclib.Core Musiclib.Syntax.Parsing

inductive Label where
  | whole | opening | ending
  deriving DecidableEq

inductive Criterion where
  | cadence | reprise

def starts (a : Passage) (xs : List Passage) : Bool :=
  xs.head? == some a && xs.all Passage.aligned

def ends (d : Criterion) (k : SpelledPitch) (a : Passage) (xs : List Passage) : Bool :=
  xs.all Passage.aligned && match xs with
  | [] => false
  | x :: _ => match d with
    | .cadence => x.opens k && (Passage.concatenate xs).cadence? k == some Cadence.perfect
    | .reprise => sameMotive a.upper x.upper

def grammar (d : Criterion) (k : SpelledPitch) (a : Passage) : Grammar Label Passage where
  terminal
    | .whole => fun _ ↦ false
    | .opening => starts a
    | .ending => ends d k a
  unary _ := []
  binary
    | .whole => [(.opening,.ending)]
    | _ => []

def rank : Label → ℕ
  | .whole => 1
  | _ => 0

def ranking (d : Criterion) (k : SpelledPitch) (a : Passage) : Ranking (grammar d k a) where
  rank := rank
  bound := 2
  lt q := by cases q <;> decide
  unary q x h := by simp [grammar] at h
  left q x y h := by
    cases q <;> simp [grammar] at h
    obtain ⟨rfl, rfl⟩ := h
    intros
    decide
  right q x y h := by
    cases q <;> simp [grammar] at h
    obtain ⟨rfl, rfl⟩ := h
    intros
    decide

abbrev Reading := Tree Label Passage

def splitAt (t : Reading) : ℕ :=
  match t with
  | .split _ l _ => l.surface.length
  | _ => 0

def boundaries (d : Criterion) (k : SpelledPitch) (a : Passage) (xs : List Passage) :=
  (parses (ranking d k a) .whole xs).map splitAt

private theorem terminal {g : Grammar Label Passage} {q : Label} {t : Reading}
    (hu : g.unary q = []) (hb : g.binary q = []) (h : Derives g q t) :
    ∃ xs, t = .leaf q xs ∧ g.terminal q xs = true := by
  cases h with
  | leaf ht => exact ⟨_, rfl, ht⟩
  | unary mem => simp [hu] at mem
  | split mem => simp [hb] at mem

theorem boundary_iff (d : Criterion) (k : SpelledPitch) (a : Passage) (xs : List Passage)
    (n : ℕ) : n ∈ boundaries d k a xs ↔ n ≤ xs.length ∧ starts a (xs.take n) = true ∧
      ends d k a (xs.drop n) = true := by
  rw [boundaries, List.mem_map]
  constructor
  · rintro ⟨t, h, rfl⟩
    obtain ⟨ht, rfl⟩ := (mem_parses _ _ _ _).mp h
    cases ht with
    | leaf bad => cases bad
    | unary mem => cases mem
    | split mem hl hr =>
      simp [grammar] at mem
      obtain ⟨rfl, rfl⟩ := mem
      obtain ⟨l, rfl, pl⟩ := terminal rfl rfl hl
      obtain ⟨r, rfl, pr⟩ := terminal rfl rfl hr
      simp only [splitAt, Tree.surface, List.take_left, List.drop_left, List.length_append]
      exact ⟨Nat.le_add_right _ _, pl, pr⟩
  · rintro ⟨bound, l, r⟩
    refine ⟨.split .whole (.leaf .opening (xs.take n)) (.leaf .ending (xs.drop n)),
      (mem_parses _ _ _ _).mpr ⟨.split (List.mem_singleton_self _) (.leaf l) (.leaf r),
        List.take_append_drop _ _⟩, ?_⟩
    simp only [splitAt, Tree.surface, List.length_take]
    omega

theorem common_iff (k : SpelledPitch) (a : Passage) (xs : List Passage) (n : ℕ) :
    (n ∈ boundaries .cadence k a xs ∧ n ∈ boundaries .reprise k a xs) ↔
      n ≤ xs.length ∧ starts a (xs.take n) = true ∧ ends .cadence k a (xs.drop n) = true ∧
      ends .reprise k a (xs.drop n) = true := by
  rw [boundary_iff, boundary_iff]
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.2.2⟩,
    fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.1⟩, ⟨h.1, h.2.1, h.2.2.2⟩⟩⟩

theorem equivalent_iff (k : SpelledPitch) (a : Passage) (xs : List Passage) :
    (∀ n, n ∈ boundaries .cadence k a xs ↔ n ∈ boundaries .reprise k a xs) ↔
    ∀ n ≤ xs.length, starts a (xs.take n) = true →
      ends .cadence k a (xs.drop n) = ends .reprise k a (xs.drop n) := by
  constructor
  · intro agree n hn hx
    have eq := agree n
    rw [boundary_iff, boundary_iff, and_iff_right hn, and_iff_right hn,
      and_iff_right hx, and_iff_right hx] at eq
    exact Bool.eq_iff_iff.mpr eq
  · intro agree n
    rw [boundary_iff, boundary_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.1, (agree n h.1 h.2.1).symm.trans h.2.2⟩,
      fun h ↦ ⟨h.1, h.2.1, (agree n h.1 h.2.1).trans h.2.2⟩⟩

namespace Example
private def k : SpelledPitch := ⟨.C,0,4⟩
private def voice (oct : ℤ) (xs : List Letter) : Voice := ⟨xs.map fun x ↦ .note ⟨x,0,oct⟩ 1⟩
private def a : Passage := ⟨voice 4 [.C,.E,.D,.C], voice 3 [.C,.C,.G,.C]⟩
private def b : Passage := ⟨voice 4 [.F,.A,.G,.F], voice 3 [.F,.F,.C,.F]⟩
private def c : Passage := ⟨voice 4 [.C,.G,.D,.C], a.bass⟩
private def echo : Passage := ⟨a.upper, voice 3 [.C,.C,.C,.C]⟩

theorem divergence :
    (2 ∈ boundaries .cadence k a [a,b,a] ∧ 2 ∈ boundaries .reprise k a [a,b,a]) ∧
    2 ∈ boundaries .cadence k a [a,b,c] ∧ 2 ∉ boundaries .reprise k a [a,b,c] ∧
    2 ∉ boundaries .cadence k a [a,b,echo] ∧ 2 ∈ boundaries .reprise k a [a,b,echo] := by
  simp only [boundary_iff]
  decide +kernel

theorem multiple :
    boundaries .cadence k a [a,a,a] = [1,2] ∧ boundaries .reprise k a [a,a,a] = [1,2] := by
  decide +kernel

end Example
end Musiclib.Syntax.Phrase.Readings
