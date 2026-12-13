import Syntax.Analysis.Semiotics

namespace Musiclib.Syntax.Styles.Interpretation
open Musiclib.Core Musiclib.Syntax.Analysis.Semiotics

inductive Figure where
  | ascent | descent | repetition
  deriving DecidableEq

inductive Role where
  | announces | intervenes | recalls | frames
  deriving DecidableEq

def Role.position : Role → Position
  | .announces => .beginning
  | .intervenes => .middle
  | .recalls => .ending
  | .frames => .whole

structure Reading where
  topic : Topic
  sense : Sense
  figure : Figure
  quotation : Option Voice
  referent : String
  expected : Option SpelledPitch
  role : Role

def observed (v : Voice) : Set Topic := {t | t ∈ cues v}

def readings (code : Convention) (p : Position) (e : Set Topic)
    (allow block : Set Reading) : Set Reading :=
  {r | (r.topic, r.sense) ∈ code ∧ r.role.position = p ∧
    r.topic ∈ e ∧ r ∈ allow ∧ r ∉ block}

variable {c : Convention} {p : Position} {e f : Set Topic} {a b d g : Set Reading}

theorem inclusion_iff : readings c p e a b ⊆ readings c p f d g ↔
    ∀ r ∈ readings c p e a b, r.topic ∈ f ∧ r ∈ d ∧ r ∉ g := by
  constructor
  · exact fun h _ hr ↦ (h hr).2.2
  · exact fun h r hr ↦ ⟨hr.1, hr.2.1, h r hr⟩

theorem cues_mono (h : e ⊆ f) : readings c p e a b ⊆ readings c p f a b :=
  inclusion_iff.mpr fun _ hr ↦ ⟨h hr.2.2.1, hr.2.2.2⟩

theorem permission_mono (h : a ⊆ d) : readings c p e a b ⊆ readings c p e d b :=
  inclusion_iff.mpr fun _ hr ↦ ⟨hr.2.2.1, h hr.2.2.2.1, hr.2.2.2.2⟩

theorem exclusion_anti (h : b ⊆ g) : readings c p e a g ⊆ readings c p e a b :=
  inclusion_iff.mpr fun _ hr ↦ ⟨hr.2.2.1, hr.2.2.2.1, fun hb ↦ hr.2.2.2.2 (h hb)⟩

theorem cues_eq_iff (h : e ⊆ f) : readings c p e a b = readings c p f a b ↔
    ∀ r ∈ readings c p f a b, r.topic ∈ e := by
  constructor
  · intro eq r hr
    rw [← eq] at hr
    exact hr.2.2.1
  · intro kept
    exact Set.Subset.antisymm (cues_mono h)
      (inclusion_iff.mpr fun r hr ↦ ⟨kept r hr, hr.2.2.2⟩)

theorem permission_eq_iff (h : a ⊆ d) : readings c p e a b = readings c p e d b ↔
    ∀ r ∈ readings c p e d b, r ∈ a := by
  constructor
  · intro eq r hr
    rw [← eq] at hr
    exact hr.2.2.2.1
  · intro kept
    exact Set.Subset.antisymm (permission_mono h)
      (inclusion_iff.mpr fun r hr ↦ ⟨hr.2.2.1, kept r hr, hr.2.2.2.2⟩)

theorem exclusion_eq_iff (h : b ⊆ g) : readings c p e a g = readings c p e a b ↔
    ∀ r ∈ readings c p e a b, r ∉ g := by
  constructor
  · intro eq r hr
    rw [← eq] at hr
    exact hr.2.2.2.2
  · intro kept
    exact Set.Subset.antisymm (exclusion_anti h)
      (inclusion_iff.mpr fun r hr ↦ ⟨hr.2.2.1, hr.2.2.2.1, kept r hr⟩)

inductive Axis where
  | preference | arousal

abbrev Evaluation := Axis → Reading → ℕ

def ranks (v : Evaluation) (axis : Axis) (r s : Reading) := v axis r ≤ v axis s

theorem total_preorder (v : Evaluation) (axis : Axis) :
    (∀ r, ranks v axis r r) ∧
    (∀ r s t, ranks v axis r s → ranks v axis s t → ranks v axis r t) ∧
    (∀ r s, ranks v axis r s ∨ ranks v axis s r) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_trans, fun _ _ ↦ le_total _ _⟩

def Compatible (accepted : Set Reading) (judgment : Axis → Reading → Reading → Prop)
    (v : Evaluation) : Prop :=
  ∀ i r s, judgment i r s → r ∈ accepted ∧ s ∈ accepted ∧ v i r < v i s

namespace Examples
open Musiclib.Syntax.Analysis.Semiotics.Example

def code : Convention := trumpet ++ court

def signal : Reading :=
  ⟨.fanfare, .announcement, .ascent, some call, "队伍", some ⟨.C, 0, 5⟩, .announces⟩

def march : Reading :=
  ⟨.march, .procession, .ascent, none, "队伍", some ⟨.G, 0, 4⟩, .announces⟩

def rite : Reading := { signal with sense := .ceremony, referent := "典礼" }

def accepted := readings code .beginning (observed call) Set.univ ∅

theorem supported : signal ∈ accepted ∧ march ∈ accepted ∧ rite ∈ accepted := by
  have fan : Topic.fanfare ∈ cues call := by decide +kernel
  have drum : Topic.march ∈ cues call := by decide +kernel
  exact ⟨⟨by decide, rfl, fan, Set.mem_univ _, Set.notMem_empty _⟩,
    ⟨by decide, rfl, drum, Set.mem_univ _, Set.notMem_empty _⟩,
    ⟨by decide, rfl, fan, Set.mem_univ _, Set.notMem_empty _⟩⟩

theorem contrast :
    Occurs ⟨call.events ++ steps.events ++ call.events⟩ call .beginning ∧
    Occurs ⟨call.events ++ steps.events ++ call.events⟩ call .ending ∧
    signal ∉ readings code .ending (observed call) Set.univ ∅ ∧
    readings code .beginning (observed steps) Set.univ ∅ ⊂ accepted ∧
    readings code .beginning (observed call) {r | r.quotation = none} ∅ ⊂ accepted ∧
    readings code .beginning (observed call) Set.univ {r | r.figure = .ascent} ⊂ accepted := by
  have h : observed steps ⊆ observed call := by
    intro t ht
    change t ∈ cues steps at ht
    change t ∈ cues call
    have hs : cues steps = [.march] := by decide +kernel
    rw [hs, List.mem_singleton] at ht
    rw [ht]
    decide +kernel
  refine ⟨return_of_call.1, return_of_call.2, fun hr ↦ ?_,
    ⟨cues_mono h, fun sub ↦ ?_⟩, ⟨permission_mono (Set.subset_univ _), fun sub ↦ ?_⟩,
    ⟨exclusion_anti (Set.empty_subset _), fun sub ↦ ?_⟩⟩
  · exact absurd hr.2.1 (by decide)
  · have hh : signal.topic ∈ cues steps := (sub supported.1).2.2.1
    exact absurd hh (by decide +kernel)
  · have hh : signal.quotation = none := (sub supported.1).2.2.2.1
    cases hh
  · exact (sub supported.1).2.2.2.2 rfl

def judgments (_ : Axis) (r s : Reading) := r = rite ∧ (s = signal ∨ s = march)

def bright (r : Reading) : ℕ := match r.sense with
  | .announcement => 2
  | .procession => 1
  | .ceremony => 0

def solemn (r : Reading) : ℕ := match r.sense with
  | .announcement => 1
  | .procession => 2
  | .ceremony => 0

theorem plural : ∃ v w : Evaluation,
    Compatible accepted judgments v ∧ Compatible accepted judgments w ∧
    v .preference march < v .preference signal ∧ v .arousal signal < v .arousal march ∧
    w .preference signal < w .preference march ∧ w .arousal march < w .arousal signal := by
  refine ⟨(fun | .preference => bright | .arousal => solemn),
    (fun | .preference => solemn | .arousal => bright), ?_, ?_,
    by decide, by decide, by decide, by decide⟩
  all_goals
    rintro i r s ⟨rfl, rfl | rfl⟩
    · exact ⟨supported.2.2, supported.1, by cases i <;> decide⟩
    · exact ⟨supported.2.2, supported.2.1, by cases i <;> decide⟩

end Examples
end Musiclib.Syntax.Styles.Interpretation
