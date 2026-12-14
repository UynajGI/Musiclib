import Syntax.Harmony.Partitions
import Syntax.Harmony.Cadences

/-!
来源与模型边界：教材归属登记在 `Syntax/Harmony/Sources.md`。本模块的 `toDominant` 谱例为本库
自拟 SATB 配音，不是外部原谱转写。`Practice` 固定音域、间距、省略与声部进行条件；
`District.check` 限大调功能树；`Rule.passing` 明确选择是否接受未确认的经过调区。
这些是本库形式化条件，不扩张为来源中的普遍断言。
-/

namespace Musiclib.Syntax.Harmony.TonalPaths
open Musiclib.Core

abbrev Column := Partitions.Column
abbrev Block := Partitions.Block
abbrev Rule := Partitions.Rule

def localTonicization (r : Practice) (x y : Column) : Bool :=
  decide (x.stop = y.start) && Partitions.tonicization r x y

def entersDistrict (r : Rule) (previous : Option Column) (b : Block) : Bool :=
  Partitions.Rule.enter r previous b

def consecutiveBlocks : List Block → List (Block × Block)
  | first :: second :: rest => (first, second) :: consecutiveBlocks (second :: rest)
  | _ => []

theorem local_conditions_iff (r : Practice) (x y : Column) :
    localTonicization r x y = true ↔
      x.stop = y.start ∧ Partitions.applied x = true ∧ y.label.entry = .stay ∧
        transition r x y = true := by
  simp [localTonicization, Partitions.tonicization, and_assoc, and_left_comm, and_comm]

theorem district_entry_conditions_iff (r : Rule) (previous : Column) (b : Block) :
    entersDistrict r (some previous) b = true ↔
      b.valid r.practice = true ∧ (r.passing || b.structural) = true ∧
        previous.stop = b.first.start ∧ b.first.label.entry != .stay ∧
        transition r.practice previous b.first = true := by
  simp [entersDistrict, Partitions.Rule.enter, and_assoc, and_comm]

theorem local_stay_is_not_district_entry {r : Rule} {previous : Column} {b : Block}
    (h : b.first.label.entry = .stay) : entersDistrict r (some previous) b = false := by
  simp [entersDistrict, Partitions.Rule.enter, h]

theorem district_entry_requires_confirmation {r : Rule} {previous : Option Column} {b : Block}
    (hpassing : r.passing = false) (h : entersDistrict r previous b = true) :
    b.structural = true := by
  simp [entersDistrict, Partitions.Rule.enter, hpassing] at h
  exact h.1.2

theorem unconfirmed_block_rejected {r : Rule} {previous : Option Column} {b : Block}
    (h : b.structural = false) :
    entersDistrict {r with passing := false} previous b = false := by
  simp [entersDistrict, Partitions.Rule.enter, h]

theorem structural_confirmation_iff (b : Block) :
    b.structural = true ↔
      ∃ x y, (x, y) ∈ b.columns.zip b.rest ∧ confirmed x y = true :=
  Partitions.structural_iff b

theorem structural_has_authentic_confirmation {b : Block} (h : b.structural = true) :
    ∃ x y, (x, y) ∈ b.columns.zip b.rest ∧
      (cadence .perfectAuthentic x.label.harmony y.label.harmony y.notes.soprano = true ∨
        cadence .imperfectAuthentic x.label.harmony y.label.harmony y.notes.soprano = true) := by
  obtain ⟨x, y, hxy, hc⟩ := (structural_confirmation_iff b).mp h
  refine ⟨x, y, hxy, ?_⟩
  simpa [confirmed] using hc

theorem valid_district_derives {r : Practice} {b : Block} (h : b.valid r = true) :
    Functional.Derives b.district.key.tonic .tonic b.tree :=
  by
  have h₁ := Bool.and_eq_true_iff.mp h
  have h₂ := Bool.and_eq_true_iff.mp h₁.1
  have h₃ := Bool.and_eq_true_iff.mp h₂.1
  have h₄ := Bool.and_eq_true_iff.mp h₃.1
  exact District.derives h₄.1

theorem finish_requires_destination {r : Rule} {last : Column}
    (h : Partitions.Rule.finish r (some last) = true) :
    r.goal last.label.harmony.key = true := by
  simpa [Partitions.Rule.finish] using h

theorem accepted_partition_is_a_path {r : Rule} {frames : List Partitions.Frame}
    {blocks : List Block} (h : Partitions.partitions r frames blocks = true) :
    Partitions.Path r frames 0 none blocks :=
  (Partitions.partitions_iff).mp h

theorem path_head_entered {r : Rule} {frames : List Partitions.Frame} {i : ℕ}
    {previous : Option Column} {first : Block} {rest : List Block}
    (h : Partitions.Path r frames i previous (first :: rest)) :
    Partitions.Rule.enter r previous first = true := by
  cases h with
  | step entered _ _ => exact entered

theorem path_every_adjacent_entry {r : Rule} {frames : List Partitions.Frame} {i : ℕ}
    {previous : Option Column} {blocks : List Block}
    (h : Partitions.Path r frames i previous blocks) :
    ∀ pair, pair ∈ consecutiveBlocks blocks →
      Partitions.Rule.enter r (some pair.1.last) pair.2 = true := by
  induction h with
  | stop _ => simp [consecutiveBlocks]
  | @step i previous first rest entered covers tail ih =>
    cases rest with
    | nil => simp [consecutiveBlocks]
    | cons second more =>
      intro pair member
      simp only [consecutiveBlocks, List.mem_cons] at member
      rcases member with member | member
      · cases member
        exact path_head_entered tail
      · exact ih pair member

theorem path_boundary_conditions {r : Rule} {frames : List Partitions.Frame} {i : ℕ}
    {previous : Option Column} {blocks : List Block}
    (h : Partitions.Path r frames i previous blocks) {pair : Block × Block}
    (hp : pair ∈ consecutiveBlocks blocks) :
    pair.2.valid r.practice = true ∧ (r.passing || pair.2.structural) = true ∧
      pair.1.last.stop = pair.2.first.start ∧ pair.2.first.label.entry != .stay ∧
      transition r.practice pair.1.last pair.2.first = true := by
  have entered := path_every_adjacent_entry h pair hp
  rcases (district_entry_conditions_iff r pair.1.last pair.2).mp entered with
    ⟨valid, status, adjacent, boundary, moves⟩
  exact ⟨valid, status, adjacent, boundary, moves⟩

theorem path_strict_boundaries_confirmed {r : Rule} {frames : List Partitions.Frame}
    {i : ℕ} {previous : Option Column} {blocks : List Block}
    (h : Partitions.Path r frames i previous blocks) (strict : r.passing = false)
    {pair : Block × Block} (hp : pair ∈ consecutiveBlocks blocks) :
    pair.2.structural = true ∧ pair.1.last.stop = pair.2.first.start ∧
      pair.2.first.label.entry != .stay ∧
      transition r.practice pair.1.last pair.2.first = true := by
  rcases path_boundary_conditions h hp with ⟨valid, status, adjacent, boundary, moves⟩
  simp [strict] at status
  exact ⟨status, adjacent, boundary, moves⟩

theorem path_strict_block_cadence {r : Rule} {frames : List Partitions.Frame}
    {i : ℕ} {previous : Option Column} {blocks : List Block}
    (h : Partitions.Path r frames i previous blocks) (strict : r.passing = false)
    {b : Block} (hb : b ∈ blocks) :
    ∃ x y, (x, y) ∈ b.columns.zip b.rest ∧
      (cadence .perfectAuthentic x.label.harmony y.label.harmony y.notes.soprano = true ∨
        cadence .imperfectAuthentic x.label.harmony y.label.harmony y.notes.soprano = true) := by
  apply structural_has_authentic_confirmation
  induction h with
  | stop _ => simp at hb
  | step entered _ _ ih =>
    rcases List.mem_cons.mp hb with rfl | later
    · exact district_entry_requires_confirmation strict entered
    · exact ih later

theorem path_strict_each_region_has_cadence {r : Rule} {frames : List Partitions.Frame}
    {i : ℕ} {previous : Option Column} {blocks : List Block}
    (h : Partitions.Path r frames i previous blocks) (strict : r.passing = false)
    {pair : Block × Block} (hp : pair ∈ consecutiveBlocks blocks) :
    ∃ x y, (x, y) ∈ pair.2.columns.zip pair.2.rest ∧
      (cadence .perfectAuthentic x.label.harmony y.label.harmony y.notes.soprano = true ∨
        cadence .imperfectAuthentic x.label.harmony y.label.harmony y.notes.soprano = true) := by
  exact structural_has_authentic_confirmation (path_strict_boundaries_confirmed h strict hp).1

theorem strict_partition_rejects_unconfirmed_boundary {r : Rule}
    {frames : List Partitions.Frame} {blocks : List Block}
    (strict : r.passing = false) (accepted : Partitions.partitions r frames blocks = true)
    {pair : Block × Block} (hp : pair ∈ consecutiveBlocks blocks)
    (unconfirmed : pair.2.structural = false) : False := by
  have path := accepted_partition_is_a_path accepted
  have confirmed := (path_strict_boundaries_confirmed path strict hp).1
  rw [unconfirmed] at confirmed
  cases confirmed

namespace Examples
open Musiclib.Syntax.Harmony.Examples

def localApplied : Column :=
  { Partitions.Example.arrival.first with
    label := ⟨⟨cMajor, .applied 4 .V7, .root⟩, .stay⟩ }

def localGoal : Column :=
  { Partitions.Example.arrival.last with
    label := ⟨⟨cMajor, .natural 4 .triad, .root⟩, .stay⟩ }

theorem local_reading_reuses_original_events :
    readScore toDominant pivotPlan =
        some (Partitions.Example.homeBlock.columns ++ Partitions.Example.arrival.columns) ∧
      localApplied.start = Partitions.Example.arrival.first.start ∧
      localApplied.stop = Partitions.Example.arrival.first.stop ∧
      localApplied.notes = Partitions.Example.arrival.first.notes ∧
      localGoal.start = Partitions.Example.arrival.last.start ∧
      localGoal.stop = Partitions.Example.arrival.last.stop ∧
      localGoal.notes = Partitions.Example.arrival.last.notes := by
  exact ⟨Partitions.Example.two_plans.1, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shared_score_uses_different_boundary_tests :
    localApplied.label.entry = .stay ∧
      Partitions.Example.arrival.first.label.entry =
        .common ⟨gMajor, .natural 3 .triad, .root⟩ ∧
      localTonicization chorale localApplied localGoal = true ∧
      route chorale toDominant opening [destination] false = true := by
  refine ⟨rfl, rfl, ?_, Musiclib.Syntax.Harmony.Examples.open_route.1⟩
  decide +kernel

theorem one_score_two_readings :
    readScore toDominant pivotPlan =
        some (Partitions.Example.homeBlock.columns ++ Partitions.Example.arrival.columns) ∧
      localTonicization chorale localApplied localGoal = true ∧
      route chorale toDominant opening [destination] false = true ∧
      route chorale toDominant opening [destination] true = false ∧
      District.check { destination with tree := closingTree cMajor } = false := by
  have h := Partitions.Example.two_plans
  have hm := Musiclib.Syntax.Harmony.Examples.open_route
  refine ⟨h.1, ?_, hm.1, hm.2.1, hm.2.2⟩
  decide +kernel

theorem same_score_has_local_and_district_readings :
    Partitions.Example.lengths (fun _ ↦ true) = [[5], [3, 2]] ∧
      Partitions.Example.lengths (sameKey gMajor) = [[3, 2]] ∧
      Partitions.Example.lengths (sameKey dbMajor) = [] := by
  have h := Partitions.Example.two_plans
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem inner_voicing_failure_preserves_outer_cadence :
    Cadences.Example.arrival.notes.soprano = Cadences.Example.upward.notes.soprano ∧
      Cadences.Example.arrival.notes.bass = Cadences.Example.upward.notes.bass ∧
      Sonata.PAC 0
          (Cadences.outer Cadences.Example.dominantPoint.notes Cadences.Example.upward.notes) ∧
      Cadences.full chorale .perfectAuthentic Cadences.Example.dominantPoint
          Cadences.Example.arrival = true ∧
      Cadences.full chorale .perfectAuthentic Cadences.Example.dominantPoint
          Cadences.Example.upward = false := by
  have h := Cadences.Example.limits
  exact ⟨rfl, rfl, h.1, h.2.2.1, h.2.1⟩

theorem local_dominant_must_reach_its_target :
    connects ⟨cMajor, .applied 4 .V7, .root⟩ ⟨cMajor, .natural 0 .triad, .root⟩ = false := by
  decide +kernel

theorem failed_local_reading_is_not_repaired_by_changing_key :
    Partitions.tonicization chorale Partitions.Example.arrival.first
        Partitions.Example.arrival.last = false ∧
      route chorale toDominant opening [destination] false = true := by
  exact ⟨Partitions.Example.two_plans.2.2.1, Musiclib.Syntax.Harmony.Examples.open_route.1⟩

end Examples
end Musiclib.Syntax.Harmony.TonalPaths
