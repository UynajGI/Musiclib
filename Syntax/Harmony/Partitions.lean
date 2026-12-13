import Syntax.Harmony.Routes

namespace Musiclib.Syntax.Harmony.Partitions
open Musiclib.Core

abbrev Column := Moment Landmark
abbrev Frame := Duration × Duration × Voicing

def frame (x : Column) : Frame := (x.start, x.stop, x.notes)

def applied (x : Column) : Bool := match x.label.harmony.kind with
  | .applied _ _ => true
  | _ => false

def tonicization (r : Practice) (x y : Column) : Bool :=
  applied x && y.label.entry == .stay && transition r x y

structure Block where
  first : Column
  rest : List Column
  tree : MusicTree Functional.Triad

def Block.columns (b : Block) := b.first :: b.rest
def Block.last (b : Block) := b.columns.getLast (by simp [columns])
def Block.frames (b : Block) := b.columns.map frame

def Block.district (b : Block) : District :=
  ⟨b.first.label.harmony.key,
    (b.columns.filter (fun x ↦ !applied x)).map (fun x ↦ (x.stop - x.start, x.label)), b.tree⟩

def Block.structural (b : Block) : Bool :=
  (b.columns.zip b.rest).any (fun p ↦ confirmed p.1 p.2)

def Block.valid (b : Block) (r : Practice) : Bool :=
  b.district.check && !applied b.last && b.rest.all (fun x ↦ x.label.entry == .stay) &&
    b.columns.all (fun x ↦ decide (x.start < x.stop) &&
      sameKey x.label.harmony.key b.district.key && realization r x.label.harmony x.notes) &&
    adjacent (fun x y ↦ decide (x.stop = y.start) && transition r x y) b.columns

theorem local_goal {b : Block} {r : Practice} (h : b.valid r = true) {x y : Column}
    (pair : (x, y) ∈ b.columns.zip b.rest) (a : applied x = true) :
    tonicization r x y = true := by
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (x, y) pair
  have stay := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hy : y ∈ b.rest := (List.of_mem_zip pair).2
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨a, List.all_eq_true.mp (Bool.and_eq_true_iff.mp stay).2 y hy⟩,
    (Bool.and_eq_true_iff.mp ht).2⟩

theorem structural_iff (b : Block) : b.structural = true ↔
    ∃ x y, (x, y) ∈ b.columns.zip b.rest ∧ confirmed x y = true := by
  simp only [Block.structural, List.any_eq_true, Prod.exists]

structure Rule where
  practice : Practice
  home : Key
  goal : Key → Bool
  passing : Bool

def Rule.enter (r : Rule) (p : Option Column) (b : Block) : Bool :=
  b.valid r.practice && (r.passing || b.structural) && match p with
    | none => b.first.label.entry == .stay && b.first.label.harmony.tonic &&
        sameKey r.home b.district.key
    | some x => decide (x.stop = b.first.start) && b.first.label.entry != .stay &&
        transition r.practice x b.first

def Rule.finish (r : Rule) (p : Option Column) := p.any (fun x ↦ r.goal x.label.harmony.key)

def chain (r : Rule) : Option Column → List Block → Bool
  | p, [] => r.finish p
  | p, b :: bs => r.enter p b && chain r (some b.last) bs

def partitions (r : Rule) (s : List Frame) (bs : List Block) : Bool :=
  chain r none bs && decide (bs.flatMap Block.frames = s)

inductive Path (r : Rule) (s : List Frame) : ℕ → Option Column → List Block → Prop where
  | stop {p} : r.finish p = true → Path r s s.length p []
  | step {i p b bs} : r.enter p b = true → (s.drop i).take b.frames.length = b.frames →
      Path r s (i + b.frames.length) (some b.last) bs → Path r s i p (b :: bs)

theorem forward (b : Block) (i : ℕ) : i < i + b.frames.length := by
  simp [Block.frames, Block.columns]

variable {r : Rule} {s : List Frame} {i : ℕ} {p : Option Column} {bs : List Block}

theorem Path.covers (h : Path r s i p bs) :
    chain r p bs = true ∧ bs.flatMap Block.frames = s.drop i := by
  induction h with
  | stop done => exact ⟨done, by simp⟩
  | @step i p b bs ha first _ ih =>
    refine ⟨Bool.and_eq_true_iff.mpr ⟨ha, ih.1⟩, ?_⟩
    rw [List.flatMap_cons, ih.2, ← List.drop_drop]
    exact (congrArg (· ++ (s.drop i).drop b.frames.length) first.symm).trans
      (List.take_append_drop _ _)

theorem path_of_cover (hi : i ≤ s.length) (ok : chain r p bs = true)
    (eq : bs.flatMap Block.frames = s.drop i) : Path r s i p bs := by
  induction bs generalizing i p with
  | nil =>
    have e := congrArg List.length eq
    simp only [List.flatMap_nil, List.length_nil, List.length_drop] at e
    have endPos : i = s.length := by omega
    subst i
    exact .stop ok
  | cons b bs ih =>
    rw [List.flatMap_cons] at eq
    have h := Bool.and_eq_true_iff.mp ok
    refine .step h.1 ?_ (ih ?_ h.2 ?_)
    · rw [← eq, List.take_left]
    · have n := congrArg List.length eq
      rw [List.length_append, List.length_drop] at n
      omega
    · rw [← List.drop_drop, ← eq, List.drop_left]

theorem partitions_iff : partitions r s bs = true ↔ Path r s 0 none bs := by
  rw [partitions, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h ↦ path_of_cover (Nat.zero_le _) h.1 (by simpa using h.2),
    fun h ↦ ⟨h.covers.1, by simpa using h.covers.2⟩⟩

def choices (r : Rule) (s : List Frame) (plans : List (List Block)) :=
  plans.filter (partitions r s)

theorem mem_choices (plans : List (List Block)) :
    bs ∈ choices r s plans ↔ bs ∈ plans ∧ Path r s 0 none bs := by
  rw [choices, List.mem_filter, partitions_iff]

namespace Example
open Harmony.Examples

private def one : Column :=
  ⟨0, 1, ⟨tonic,.stay⟩, ⟨⟨.C,0,5⟩, ⟨.E,0,4⟩, ⟨.C,0,4⟩, ⟨.C,0,3⟩⟩⟩
private def two : Column :=
  ⟨1, 2, ⟨dominantSeventh,.stay⟩, ⟨⟨.B,0,4⟩, ⟨.F,0,4⟩, ⟨.D,0,4⟩, ⟨.G,0,2⟩⟩⟩
private def three : Column := { one with start := 2, stop := 3 }
private def four : Column :=
  ⟨3, 4, ⟨⟨gMajor,.primary .V7,.root⟩,.common ⟨gMajor,.natural 3 .triad,.root⟩⟩,
    ⟨⟨.C,0,5⟩, ⟨.F,1,4⟩, ⟨.A,0,3⟩, ⟨.D,0,3⟩⟩⟩
private def five : Column :=
  ⟨4, 5, ⟨⟨gMajor,.natural 0 .triad,.root⟩,.stay⟩, ⟨⟨.B,0,4⟩, ⟨.G,0,4⟩, ⟨.G,0,3⟩, ⟨.G,0,2⟩⟩⟩
private def localD : Column :=
  { four with label := ⟨⟨cMajor,.applied 4 .V7,.root⟩,.stay⟩ }
private def localG : Column :=
  { five with label := ⟨⟨cMajor,.natural 4 .triad,.root⟩,.stay⟩ }

def homeBlock : Block := ⟨one, [two, three], opening.tree⟩
def arrival : Block := ⟨four, [five], destination.tree⟩
def unsplit : Block := ⟨one, [two, three, localD, localG],
  .join .left opening.tree (.event Functional.Examples.chordV)⟩

def lengths (goal : Key → Bool) : List (List ℕ) :=
  (choices ⟨chorale, cMajor, goal, false⟩ unsplit.frames [[unsplit], [homeBlock, arrival]]).map
    (fun xs ↦ xs.map fun b ↦ b.frames.length)

set_option maxHeartbeats 2400000 in
theorem two_plans :
    readScore toDominant pivotPlan = some (homeBlock.columns ++ arrival.columns) ∧
    tonicization chorale localD localG = true ∧ tonicization chorale four five = false ∧
    lengths (fun _ ↦ true) = [[5], [3, 2]] ∧ lengths (sameKey gMajor) = [[3, 2]] ∧
    lengths (sameKey dbMajor) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem passing_only :
    let b : Block := ⟨one, [], .event Functional.Examples.chordI⟩
    let r : Rule := ⟨chorale, cMajor, sameKey cMajor, true⟩
    b.structural = false ∧ partitions r b.frames [b] = true ∧
    partitions { r with passing := false } b.frames [b] = false := by decide +kernel

end Example
end Musiclib.Syntax.Harmony.Partitions
