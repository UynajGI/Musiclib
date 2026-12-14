import Syntax.Analysis.PreferenceOrder
import Syntax.Analysis.HeadFormation

namespace Musiclib.Syntax.Analysis.GTTM.ConstrainedPreference
open Musiclib.Core SpanPreference PreferenceOrder Musiclib.Syntax.Analysis.GTTM.HeadFormation

variable {m : Meter} {g : Group}

def feasible (hard : Reading m g → Bool) (rs : List (Reading m g)) :=
  rs.filter hard

def hardThenOptimize (cs : List (Cue m g)) (hard : Reading m g → Bool)
    (rs : List (Reading m g)) :=
  select cs (feasible hard rs)

def optimizeThenHard (cs : List (Cue m g)) (hard : Reading m g → Bool)
    (rs : List (Reading m g)) :=
  feasible hard (select cs rs)

theorem commute_of_shared_max {cs : List (Cue m g)} {hard : Reading m g → Bool}
    {rs : List (Reading m g)}
    (shared : ∃ r ∈ feasible hard rs, r ∈ select cs rs) :
    hardThenOptimize cs hard rs = optimizeThenHard cs hard rs := by
  obtain ⟨r, hr, hs⟩ := shared
  have global := (select_iff cs rs r).mp hs
  have localMax : r ∈ select cs (feasible hard rs) :=
    (select_iff cs (feasible hard rs) r).mpr ⟨hr, fun s hsf ↦ global.2 s
      ((List.mem_filter.mp hsf).1)⟩
  change select cs (feasible hard rs) = (select cs rs).filter hard
  rw [select_eq_tied localMax, select_eq_tied hs]
  simp only [feasible, List.filter_filter]
  apply List.filter_congr
  intro s _
  simp [Bool.and_comm]

theorem empty_domain {cs : List (Cue m g)} {hard : Reading m g → Bool}
    {rs : List (Reading m g)} (empty : feasible hard rs = []) :
    hardThenOptimize cs hard rs = [] ∧ optimizeThenHard cs hard rs = [] := by
  constructor
  · change select cs (feasible hard rs) = []
    rw [empty, select_eq_lex]
    rfl
  · change (select cs rs).filter hard = []
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    rcases List.mem_filter.mp hr with ⟨hs, hh⟩
    have hsource := (select_iff cs rs r).mp hs |>.1
    have hmem : r ∈ feasible hard rs := List.mem_filter.mpr ⟨hsource, hh⟩
    rw [empty] at hmem
    exact List.not_mem_nil hmem

theorem commute_iff {cs : List (Cue m g)} {hard : Reading m g → Bool}
    {rs : List (Reading m g)} :
    hardThenOptimize cs hard rs = optimizeThenHard cs hard rs ↔
      feasible hard rs = [] ∨ ∃ r ∈ feasible hard rs, r ∈ select cs rs := by
  constructor
  · intro equal
    by_cases empty : feasible hard rs = []
    · exact Or.inl empty
    · right
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil (select cs (feasible hard rs))
        ((select_nonempty cs (feasible hard rs)).mpr empty)
      have hfeasible := ((select_iff cs (feasible hard rs) r).mp hr).1
      have hboth : r ∈ optimizeThenHard cs hard rs := by
        rw [← equal]
        exact hr
      have hglobal := List.mem_filter.mp hboth
      exact ⟨r, hfeasible, hglobal.1⟩
  rintro (empty | shared)
  · exact (empty_domain (cs := cs) empty).1.trans (empty_domain (cs := cs) empty).2.symm
  · exact commute_of_shared_max shared

theorem tied_candidate_retained {cs : List (Cue m g)} {hard : Reading m g → Bool}
    {rs : List (Reading m g)} {r s : Reading m g}
    (hmax : r ∈ select cs rs)
    (hs : s ∈ feasible hard rs) (tie : PreferenceOrder.profile cs s =
      PreferenceOrder.profile cs r) :
    s ∈ hardThenOptimize cs hard rs := by
  apply (select_iff cs (feasible hard rs) s).mpr
  refine ⟨hs, ?_⟩
  intro t ht
  have global := (select_iff cs rs r).mp hmax
  rw [tie]
  exact global.2 t ((List.mem_filter.mp ht).1)

theorem excluded_global_max_difference {cs : List (Cue m g)}
    {hard : Reading m g → Bool} {rs : List (Reading m g)}
    (hne : feasible hard rs ≠ [])
    (excluded : ¬ ∃ r ∈ feasible hard rs, r ∈ select cs rs) :
    optimizeThenHard cs hard rs = [] ∧ hardThenOptimize cs hard rs ≠ [] ∧
      hardThenOptimize cs hard rs ≠ optimizeThenHard cs hard rs := by
  have filtered_empty : optimizeThenHard cs hard rs = [] := by
    change (select cs rs).filter hard = []
    by_contra hne2
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne2
    rcases List.mem_filter.mp hr with ⟨hmax, hh⟩
    exact excluded ⟨r, List.mem_filter.mpr
      ⟨(select_iff cs rs r).mp hmax |>.1, hh⟩, hmax⟩
  have selected_nonempty : hardThenOptimize cs hard rs ≠ [] := by
    change select cs (feasible hard rs) ≠ []
    exact (select_nonempty cs (feasible hard rs)).mpr hne
  exact ⟨filtered_empty, selected_nonempty, fun equal ↦ selected_nonempty
    (equal.trans filtered_empty)⟩

def phaseConstraint (period residue : ℕ) : Reading m g → Bool :=
  fun r ↦ decide (0 < period ∧ residue < period ∧ r.head.tick % period = residue)

def reductionBranchCount (r : Reading m g) := (branches r.time).length

def headMatches (a : Attack) : Reading m g → Bool := fun r ↦ decide (r.head = a)

-- 二叉分组源于本库 Group 的构造约定；GTTM 原著的分组规则不受本定义限制。
def directGroupBranchCount : Group → ℕ
  | .block _ _ => 0
  | .split _ _ => 2

theorem direct_group_branch_count_block (a : Attack) (xs : List Attack) :
    directGroupBranchCount (.block a xs) = 0 := rfl

theorem direct_group_branch_count_split (l r : Group) :
    directGroupBranchCount (.split l r) = 2 := rfl

theorem direct_group_branch_count_range (g : Group) :
    directGroupBranchCount g = 0 ∨ directGroupBranchCount g = 2 := by
  cases g with
  | block _ _ => exact Or.inl rfl
  | split _ _ => exact Or.inr rfl

def directBranchConstraint (count : ℕ) : Reading m g → Bool :=
  fun _ ↦ decide (directGroupBranchCount g = count)

theorem direct_branch_constraint_fixed_group (count : ℕ) (rs : List (Reading m g)) :
    feasible (directBranchConstraint count) rs =
      if directGroupBranchCount g = count then rs else [] := by
  by_cases h : directGroupBranchCount g = count <;>
    simp [feasible, directBranchConstraint, h]

def specialCenterConstraint {Op : Type} (policy : Policy Op) (children : List Child)
    (witnesses : List (Witness Op)) : Reading m g → Bool :=
  fun r ↦ witnesses.any fun w ↦ decide (r.head ∈ w.result.events) &&
    HeadFormation.check policy children w

theorem special_center_iff {Op : Type} (policy : Policy Op) (children : List Child)
    (witnesses : List (Witness Op)) (r : Reading m g) :
    specialCenterConstraint policy children witnesses r = true ↔
      ∃ w ∈ witnesses, r.head ∈ w.result.events ∧
        Forms policy children w w.result := by
  simp only [specialCenterConstraint, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hw, member, checked⟩
    exact ⟨w, hw, member, (HeadFormation.check_iff policy children w w.result).mp
      ⟨checked, rfl⟩⟩
  · rintro ⟨w, hw, member, formed⟩
    exact ⟨w, hw, member,
      ((HeadFormation.check_iff policy children w w.result).mpr formed).1⟩

def groupingPhaseCenterConstraint {Op : Type} (count period residue : ℕ)
    (policy : Policy Op) (children : List Child) (witnesses : List (Witness Op)) :
    Reading m g → Bool := fun r ↦
      directBranchConstraint count r && phaseConstraint period residue r &&
        specialCenterConstraint policy children witnesses r

theorem grouping_phase_center_iff {Op : Type} (count period residue : ℕ)
    (policy : Policy Op) (children : List Child) (witnesses : List (Witness Op))
    (r : Reading m g) :
    groupingPhaseCenterConstraint count period residue policy children witnesses r = true ↔
      directGroupBranchCount g = count ∧ 0 < period ∧ residue < period ∧
      r.head.tick % period = residue ∧ ∃ w ∈ witnesses, r.head ∈ w.result.events ∧
        Forms policy children w w.result := by
  simp only [groupingPhaseCenterConstraint, directBranchConstraint, phaseConstraint,
    Bool.and_eq_true, decide_eq_true_eq, special_center_iff, and_assoc]

theorem mem_grouping_phase_center_iff {Op : Type} (count period residue : ℕ)
    (policy : Policy Op) (children : List Child) (witnesses : List (Witness Op))
    (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ feasible (groupingPhaseCenterConstraint count period residue policy children witnesses) rs ↔
      r ∈ rs ∧ directGroupBranchCount g = count ∧ 0 < period ∧ residue < period ∧
      r.head.tick % period = residue ∧ ∃ w ∈ witnesses, r.head ∈ w.result.events ∧
        Forms policy children w w.result := by
  simp only [feasible, List.mem_filter, grouping_phase_center_iff]

theorem grouping_phase_center_eq_filters {Op : Type} (count period residue : ℕ)
    (policy : Policy Op) (children : List Child) (witnesses : List (Witness Op))
    (rs : List (Reading m g)) :
    feasible (groupingPhaseCenterConstraint count period residue policy children witnesses) rs =
      feasible (specialCenterConstraint policy children witnesses)
        (feasible (phaseConstraint period residue)
          (feasible (directBranchConstraint count) rs)) := by
  simp only [feasible, List.filter_filter]
  apply List.filter_congr
  intro r _
  simp [groupingPhaseCenterConstraint, Bool.and_assoc, Bool.and_comm]

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example (commonTime phrase opening dominant closing cadence)
open SpanPreference.Example (openingHead closingHead alternative)

private def readings : List (Reading commonTime phrase) := [openingHead, closingHead, alternative]

private def neutral : Cue commonTime phrase := fun _ ↦ 0

private def openingPriority : Cue commonTime phrase :=
  fun r ↦ if headMatches opening r then 1 else 0

private def formationPolicy : Policy ℤ := HeadFormation.Example.policy

private def withoutRetention : Policy ℤ := { formationPolicy with keep := fun _ _ _ _ ↦ false }

private def formationChildren : List Child := HeadFormation.Example.children

private def openingWitness : Witness ℤ := .ordinary HeadFormation.Example.one

private def closingRetentionWitness : Witness ℤ :=
  .retention HeadFormation.Example.three HeadFormation.Example.four
    ⟨dominant, closing⟩

private def tiedWitnesses : List (Witness ℤ) := [openingWitness, closingRetentionWitness]
private def closingWitnesses : List (Witness ℤ) := [closingRetentionWitness]

private theorem neutral_select (rs : List (Reading commonTime phrase)) :
    select [neutral] rs = rs := by
  rw [select_eq_lex]
  unfold PreferenceOrder.maxima PreferenceOrder.profile
  simp [neutral]

theorem phrase_direct_branch_count : directGroupBranchCount phrase = 2 := rfl

theorem phrase_direct_branch_filter :
    feasible (directBranchConstraint 2) readings = readings ∧
    feasible (directBranchConstraint 1) readings = [] := by
  simp [direct_branch_constraint_fixed_group, phrase_direct_branch_count]

theorem reduction_branch_counts :
    reductionBranchCount openingHead = 3 ∧ reductionBranchCount closingHead = 3 ∧
    reductionBranchCount alternative = 3 := by
  decide +kernel

theorem phase_filter :
    feasible (phaseConstraint 3 1) readings = [closingHead, alternative] := rfl

theorem head_formations_licensed :
    HeadFormation.check formationPolicy formationChildren openingWitness = true ∧
    HeadFormation.check formationPolicy formationChildren closingRetentionWitness = true ∧
    specialCenterConstraint formationPolicy formationChildren tiedWitnesses openingHead = true ∧
    specialCenterConstraint formationPolicy formationChildren tiedWitnesses closingHead = true := by
  decide +kernel

private def combined (residue : ℕ) : Reading commonTime phrase → Bool :=
  groupingPhaseCenterConstraint 2 3 residue formationPolicy formationChildren tiedWitnesses

theorem tied_combined_domain :
    feasible (combined 1) readings = [closingHead, alternative] ∧
    hardThenOptimize [neutral] (combined 1) readings = [closingHead, alternative] ∧
    optimizeThenHard [neutral] (combined 1) readings = [closingHead, alternative] := by
  have domain : feasible (combined 1) readings = [closingHead, alternative] := rfl
  simp only [hardThenOptimize, optimizeThenHard, neutral_select, domain, and_self]

theorem incompatible_phase_empty :
    feasible (combined 2) readings = [] ∧
    hardThenOptimize [neutral] (combined 2) readings = [] ∧
    optimizeThenHard [neutral] (combined 2) readings = [] := by
  have empty : feasible (combined 2) readings = [] := rfl
  exact ⟨empty, empty_domain empty⟩

private def cadenceBlock : Reading commonTime (.block dominant [closing]) :=
  ⟨cadence, cadence, by decide +kernel, by decide +kernel⟩

private def cadenceSplit : Reading commonTime (.split (.block dominant []) (.block closing [])) :=
  ⟨cadence, cadence, by decide +kernel, by decide +kernel⟩

private def retained (policy : Policy ℤ) : Reading m g → Bool :=
  groupingPhaseCenterConstraint 2 4 0 policy formationChildren closingWitnesses

theorem grouping_effect :
    cadenceBlock.time = cadenceSplit.time ∧ cadenceBlock.prolong = cadenceSplit.prolong ∧
    feasible (retained formationPolicy) [cadenceSplit] = [cadenceSplit] ∧
    feasible (retained formationPolicy) [cadenceBlock] = [] ∧
    feasible (groupingPhaseCenterConstraint 0 4 0 formationPolicy formationChildren
      closingWitnesses) [cadenceBlock] = [cadenceBlock] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem retention_effect :
    feasible (phaseConstraint 4 0) readings = readings ∧
    feasible (retained formationPolicy) readings = [closingHead, alternative] ∧
    HeadFormation.check withoutRetention formationChildren closingRetentionWitness = false ∧
    feasible (retained withoutRetention) readings = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem preference_effect :
    select [openingPriority] readings = [openingHead] ∧
    hardThenOptimize [openingPriority] (retained formationPolicy) readings =
      [closingHead, alternative] ∧
    optimizeThenHard [openingPriority] (retained formationPolicy) readings = [] ∧
    hardThenOptimize [openingPriority] (retained formationPolicy) readings ≠
      optimizeThenHard [openingPriority] (retained formationPolicy) readings := by
  have global : select [openingPriority] readings = [openingHead] := rfl
  have first : hardThenOptimize [openingPriority] (retained formationPolicy) readings =
      [closingHead, alternative] := by
    rw [hardThenOptimize, retention_effect.2.1]
    rfl
  have last : optimizeThenHard [openingPriority] (retained formationPolicy) readings = [] := by
    rw [optimizeThenHard, global]
    rfl
  exact ⟨global, first, last, by rw [first, last]; simp⟩

end Example
end Musiclib.Syntax.Analysis.GTTM.ConstrainedPreference
