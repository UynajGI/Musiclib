import Syntax.Phrase.Melody

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

def rhythm (v : Voice) := v.events.map Event.duration

def material (v : Voice) : Bool := sounded v && decide (2 ≤ v.events.length)

def sameMotive (a b : Voice) : Bool :=
  material a && material b && intervals a == intervals b && rhythm a == rhythm b

def window (v : Voice) (start size : ℕ) : Voice := ⟨(v.events.drop start).take size⟩

def occurrences (m v : Voice) : List ℕ :=
  (List.range v.events.length).filter fun i ↦ sameMotive m (window v i m.events.length)

theorem occurrence_iff (m v : Voice) (i : ℕ) : i ∈ occurrences m v ↔
    i < v.events.length ∧ sameMotive m (window v i m.events.length) = true := by
  simp [occurrences]

namespace Edit

inductive Step where
  | keep | replace | erase | insert
  deriving DecidableEq

def charge : Step → ℕ
  | .keep => 0
  | _ => 1

variable {α : Type} [DecidableEq α]

def pair (x y : α) : Step := if x = y then .keep else .replace

def distance : List α → List α → ℕ
  | [], ys => ys.length
  | x :: xs, [] => xs.length + 1
  | x :: xs, y :: ys =>
    min (distance xs ys + charge (pair x y))
      (min (distance xs (y :: ys) + 1) (distance (x :: xs) ys + 1))
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

end Edit

def eventEditCost : List Event → List Event → ℕ := Edit.distance

def editOccurrences (m v : Voice) (budget : ℕ) : List (ℕ × ℕ) :=
  (List.range (v.events.length + 1)).flatMap fun start =>
    ((List.range (v.events.length + 1)).filter fun size =>
      decide (start + size ≤ v.events.length) &&
        decide (eventEditCost m.events (window v start size).events ≤ budget)).map
      fun size => (start,size)

theorem editOccurrence_iff (m v : Voice) (budget start size : ℕ) :
    (start,size) ∈ editOccurrences m v budget ↔
      start ≤ v.events.length ∧ start + size ≤ v.events.length ∧
        eventEditCost m.events (window v start size).events ≤ budget := by
  simp [editOccurrences, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true]
  omega

def realStep (step : Interval) (a b : Voice) : Bool :=
  match pitches a, pitches b with
  | p :: _, q :: _ => step.chromatic != 0 && Interval.between p q == step && sameMotive a b
  | _, _ => false

def sequenceOf (step : Interval) (copies : List Voice) : Bool :=
  decide (2 ≤ copies.length) && (copies.zipWith (realStep step) copies.tail).all id

theorem realStep_contour {step : Interval} {a b : Voice} (h : realStep step a b = true) :
    contour a = contour b := by
  unfold realStep at h
  split at h
  · simp only [sameMotive, Bool.and_eq_true, beq_iff_eq] at h
    exact congrArg (fun xs : List Interval ↦ xs.map fun i ↦ i.chromatic.sign) h.2.1.2
  all_goals contradiction

def fragmentAt (source part : Voice) (start : ℕ) : Bool :=
  decide (part.events.length < source.events.length) && (occurrences part source).contains start

def divide (v : Voice) (i : ℕ) : Voice × Voice := (⟨v.events.take i⟩, ⟨v.events.drop i⟩)

def exchange (v : Voice) (i : ℕ) : Voice := join (divide v i).2 (divide v i).1

theorem divide_join (v : Voice) (i : ℕ) : join (divide v i).1 (divide v i).2 = v := by
  simp [join, divide]

theorem exchange_span (v : Voice) (i : ℕ) : span (exchange v i) = span v := by
  rw [exchange, span_join, add_comm, ← span_join, divide_join]

def stretchEvent (k : Duration) : Event → Event
  | .note p d => .note p (k * d)
  | .rest d => .rest (k * d)

def stretch (k : Duration) (v : Voice) : Voice := ⟨v.events.map (stretchEvent k)⟩

theorem stretch_span (k : Duration) (v : Voice) : span (stretch k v) = k * span v := by
  obtain ⟨xs⟩ := v
  induction xs with
  | nil => simp [span, stretch, Voice.elapsed]
  | cons e xs ih =>
    change Voice.elapsed (xs.map (stretchEvent k)) = k * Voice.elapsed xs at ih
    change Voice.elapsed ((e :: xs).map (stretchEvent k)) = k * Voice.elapsed (e :: xs)
    have hd : (stretchEvent k e).duration = k * e.duration := by cases e <;> rfl
    simp only [List.map_cons, Voice.elapsed, List.sum_cons, hd, mul_add] at ih ⊢
    rw [ih]

def augmentation (k : Duration) (a b : Voice) : Bool :=
  decide (1 < k) && sameMotive (stretch k a) b

def diminution (k : Duration) (a b : Voice) : Bool :=
  decide (0 < k ∧ k < 1) && sameMotive (stretch k a) b

def variationStep (a b : Voice) : Bool :=
  material a && material b && a.events.length == b.events.length &&
    ((contour a == contour b && intervals a != intervals b && rhythm a == rhythm b) ||
     (intervals a == intervals b && rhythm a != rhythm b))

def developingVariation (stages : List Voice) : Bool :=
  decide (3 ≤ stages.length) &&
    (stages.zipWith variationStep stages.tail).all id &&
    match stages.head?, stages.getLast? with
    | some a, some b => !sameMotive a b
    | _, _ => false

section
private def cell : Voice := ⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.D,0,4⟩ 1]⟩
private def secondCell : Voice := ⟨[.note ⟨.D,0,4⟩ 1, .note ⟨.E,0,4⟩ 1]⟩
private def thirdCell : Voice := ⟨[.note ⟨.E,0,4⟩ 1, .note ⟨.F,1,4⟩ 1]⟩
private def altered : Voice := ⟨[.note ⟨.E,0,4⟩ 1, .note ⟨.F,0,4⟩ 1]⟩
private def extended : Voice := ⟨[.note ⟨.E,0,4⟩ 1, .note ⟨.F,0,4⟩ 2]⟩

example : occurrences cell (join cell secondCell) = [0,2] ∧
    fragmentAt (join cell secondCell) cell 2 = true ∧ fragmentAt cell cell 0 = false := by
  decide +kernel

example : sequenceOf ⟨1,2⟩ [cell, secondCell, thirdCell] = true ∧
    sequenceOf ⟨1,2⟩ [cell, secondCell, altered] = false := by decide +kernel

example : exchange (join cell altered) 2 = join altered cell ∧
    developingVariation [cell, altered, extended] = true ∧
    developingVariation [cell, secondCell, thirdCell] = false := by decide +kernel

example : augmentation 2 cell (stretch 2 secondCell) = true ∧
    diminution (NNRat.divNat 1 2) (stretch 2 cell) cell = true ∧
    diminution (NNRat.divNat 1 2) extended altered = false := by decide +kernel

example : eventEditCost cell.events (window (join cell secondCell) 0 3).events = 1 ∧
    (0,3) ∈ editOccurrences cell (join cell secondCell) 1 := by decide +kernel
end

end Musiclib.Syntax.Phrase
