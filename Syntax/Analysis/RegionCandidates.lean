import Syntax.Analysis.SpanContext
import Syntax.Analysis.RegionAttachment

namespace Musiclib.Syntax.Analysis.GTTM.RegionCandidates
open Musiclib.Core SpanPreference
open SpanContext (Frame Applies nearest nearest_iff nearest_nonempty preferBeginning)
open RegionAttachment (Follows Separates)

variable {m : Meter} {g : Group}

abbrev Eligible (cs : List Frame) (r : Reading m g) : Prop :=
  ∃ c ∈ cs, c.larger.events = c.pre ++ g.events ++ c.post ∧
    g.events.length < c.larger.events.length ∧ c.canBegin r.head = true

theorem applies_iff (cs : List Frame) (rs : List (Reading m g)) :
    Applies cs rs ↔ ∃ r ∈ rs, Eligible cs r := by
  constructor
  · rintro ⟨c, hc, eq, lt, r, hr, ok⟩
    exact ⟨r, hr, c, hc, eq, lt, ok⟩
  · rintro ⟨r, hr, c, hc, eq, lt, ok⟩
    exact ⟨c, hc, eq, lt, r, hr, ok⟩

def eligible (cs : List Frame) (rs : List (Reading m g)) :=
  rs.filter fun r ↦ decide (Eligible cs r)

theorem eligible_iff (cs : List Frame) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ eligible cs rs ↔ r ∈ rs ∧ Eligible cs r := by
  rw [eligible, List.mem_filter, decide_eq_true_eq]

def preferEligible (cs : List Frame) (rs : List (Reading m g)) :=
  if Applies cs rs then nearest (eligible cs rs) else rs

theorem beginning_idle {cs : List Frame} {rs : List (Reading m g)} (h : ¬ Applies cs rs) :
    preferEligible cs rs = rs := by
  simp [preferEligible, h]

theorem beginning_iff (cs : List Frame) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ preferEligible cs rs ↔ r ∈ rs ∧ (Applies cs rs → Eligible cs r ∧
      ∀ s ∈ rs, Eligible cs s → headPosition r.time ≤ headPosition s.time) := by
  by_cases h : Applies cs rs
  · rw [preferEligible, ite_eq_left h, nearest_iff, eligible_iff]
    constructor
    · rintro ⟨⟨hr, er⟩, low⟩
      exact ⟨hr, fun _ ↦ ⟨er, fun s hs es ↦ low s ((eligible_iff _ _ _).mpr ⟨hs, es⟩)⟩⟩
    · rintro ⟨hr, ok⟩
      obtain ⟨er, low⟩ := ok h
      refine ⟨⟨hr, er⟩, fun s hs ↦ ?_⟩
      obtain ⟨hs, es⟩ := (eligible_iff _ _ _).mp hs
      exact low s hs es
  · simp [beginning_idle h, h]

theorem beginning_nonempty (cs : List Frame) (rs : List (Reading m g)) :
    preferEligible cs rs ≠ [] ↔ rs ≠ [] := by
  by_cases h : Applies cs rs
  · rw [preferEligible, ite_eq_left h, nearest_nonempty]
    obtain ⟨r, hr, er⟩ := (applies_iff cs rs).mp h
    exact iff_of_true (List.ne_nil_of_mem ((eligible_iff cs rs r).mpr ⟨hr, er⟩))
      (List.ne_nil_of_mem hr)
  · rw [beginning_idle h]

theorem beginning_tied {cs : List Frame} {rs : List (Reading m g)} {r s : Reading m g}
    (hr : r ∈ rs) (hs : s ∈ rs) (er : Eligible cs r) (es : Eligible cs s)
    (eq : headPosition r.time = headPosition s.time) :
    r ∈ preferEligible cs rs ↔ s ∈ preferEligible cs rs := by
  rw [beginning_iff, beginning_iff, eq]
  exact ⟨fun h ↦ ⟨hs, fun a ↦ ⟨es, (h.2 a).2⟩⟩, fun h ↦ ⟨hr, fun a ↦ ⟨er, (h.2 a).2⟩⟩⟩

theorem all_eligible {cs : List Frame} {rs : List (Reading m g)}
    (h : ∀ r ∈ rs, Eligible cs r) : preferEligible cs rs = preferBeginning cs rs := by
  have eq : eligible cs rs = rs := by
    unfold eligible
    apply List.filter_eq_self.mpr
    exact fun r hr ↦ decide_eq_true (h r hr)
  rw [preferEligible, preferBeginning, eq]

structure Region where
  first : Attack
  last : Attack
  events : List Attack

def Inside (z : Region) (k : Attack) : Prop :=
  k ∈ z.events ∧ z.first ∈ z.events ∧ z.last ∈ z.events ∧
    z.first.tick < k.tick ∧ k.tick < z.last.tick

def interior (z : Region) :=
  z.events.filter fun k ↦ decide (z.first ∈ z.events ∧ z.last ∈ z.events ∧
    z.first.tick < k.tick ∧ k.tick < z.last.tick)

theorem interior_iff (z : Region) (k : Attack) : k ∈ interior z ↔ Inside z k := by
  rw [interior, List.mem_filter, decide_eq_true_eq, Inside]

def leaders (z : Region) (score : Attack → ℕ) :=
  (interior z).filter fun k ↦ decide (∀ x ∈ interior z, score x ≤ score k)

theorem leaders_iff (z : Region) (score : Attack → ℕ) (k : Attack) :
    k ∈ leaders z score ↔ Inside z k ∧ ∀ x, Inside z x → score x ≤ score k := by
  simp only [leaders, List.mem_filter, decide_eq_true_eq, interior_iff]

theorem leaders_nonempty (z : Region) (score : Attack → ℕ) :
    leaders z score ≠ [] ↔ interior z ≠ [] := by
  constructor
  · intro h empty
    apply h
    simp [leaders, empty]
  intro h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨y, hy, top⟩ := (interior z).toFinset.exists_max_image score
    ⟨x, List.mem_toFinset.mpr hx⟩
  refine List.ne_nil_of_mem ((leaders_iff z score y).mpr ⟨?_, ?_⟩)
  · exact (interior_iff z y).mp (List.mem_toFinset.mp hy)
  · exact fun k hk ↦ top k (List.mem_toFinset.mpr ((interior_iff z k).mpr hk))

theorem leaders_tied {z : Region} {score : Attack → ℕ} {k l : Attack}
    (hk : Inside z k) (hl : Inside z l) (eq : score k = score l) :
    k ∈ leaders z score ↔ l ∈ leaders z score := by
  rw [leaders_iff, leaders_iff, eq]
  exact ⟨fun h ↦ ⟨hl, h.2⟩, fun h ↦ ⟨hk, h.2⟩⟩

def FollowsAll (z : Region) (score : Attack → ℕ) (t p : Tree) : Prop :=
  ∀ k, Inside z k → (∀ x, Inside z x → score x ≤ score k) → Follows t p z.first k z.last

def checkRegion (z : Region) (score : Attack → ℕ) (t p : Tree) :=
  (leaders z score).all fun k ↦ RegionAttachment.check t p z.first k z.last

theorem checkRegion_iff (z : Region) (score : Attack → ℕ) (t p : Tree) :
    checkRegion z score t p = true ↔ FollowsAll z score t p := by
  simp only [checkRegion, List.all_eq_true, RegionAttachment.check_iff, leaders_iff,
    FollowsAll, and_imp]

def ofTree (t : Tree) (a b : Attack) : Region := ⟨a, b, t.surface⟩

def checkTree (t p : Tree) (a b : Attack) (score : Attack → ℕ) :=
  checkRegion (ofTree t a b) score t p

theorem checkTree_iff (t p : Tree) (a b : Attack) (score : Attack → ℕ)
    (ha : a ∈ t.surface) (hb : b ∈ t.surface) :
    checkTree t p a b score = true ↔ ∀ k ∈ t.surface, a.tick < k.tick → k.tick < b.tick →
      (∀ x ∈ t.surface, a.tick < x.tick → x.tick < b.tick → score x ≤ score k) →
      (Separates t a k b → Depends (branches p) a k) ∧
      (Separates t b k a → Depends (branches p) b k) := by
  simp only [checkTree, checkRegion_iff, FollowsAll, Inside, ofTree, ha, hb, true_and, and_imp]
  constructor
  · intro h k hk left right top
    have both := h k hk left right top
    exact ⟨fun sep ↦ (both.1 sep).2, fun sep ↦ (both.2 sep).2⟩
  · intro h k hk left right top
    have both := h k hk left right top
    exact ⟨fun sep ↦ ⟨fun eq ↦ left.ne (congrArg Attack.tick eq), both.1 sep⟩,
      fun sep ↦ ⟨fun eq ↦ right.ne (congrArg Attack.tick eq.symm), both.2 sep⟩⟩

theorem reading_region (r : Reading m g) (a b : Attack) (score : Attack → ℕ) :
    checkTree r.time r.prolong a b score =
      checkRegion (ofTree r.prolong a b) score r.time r.prolong := by
  unfold checkTree ofTree
  rw [r.timed.1, r.projected.1]

def preferTrees (z : Region) (score : Attack → ℕ) (t : Tree) (ps : List Tree) :=
  if ps.any (checkRegion z score t) then ps.filter (checkRegion z score t) else ps

theorem preferTrees_iff (z : Region) (score : Attack → ℕ) (t : Tree) (ps : List Tree) (p : Tree) :
    p ∈ preferTrees z score t ps ↔ p ∈ ps ∧
      ((∃ q ∈ ps, FollowsAll z score t q) → FollowsAll z score t p) := by
  unfold preferTrees
  split <;> rename_i h
  · simp only [List.any_eq_true, checkRegion_iff] at h
    simp [checkRegion_iff, h]
  · simp only [List.any_eq_true, checkRegion_iff] at h
    simp [h]

theorem preferTrees_idle {z : Region} (h : interior z = []) (score : Attack → ℕ)
    (t : Tree) (ps : List Tree) : preferTrees z score t ps = ps := by
  unfold preferTrees
  split
  · apply List.filter_eq_self.mpr
    intro p _
    simp [checkRegion, leaders, h]
  · rfl

theorem preferTrees_nonempty (z : Region) (score : Attack → ℕ) (t : Tree) (ps : List Tree) :
    preferTrees z score t ps ≠ [] ↔ ps ≠ [] := by
  unfold preferTrees
  split
  · rename_i h
    rw [List.any_eq_true] at h
    obtain ⟨q, hq, ok⟩ := h
    have mem : q ∈ ps.filter (checkRegion z score t) := List.mem_filter.mpr ⟨hq, ok⟩
    exact iff_of_true (List.ne_nil_of_mem mem) (List.ne_nil_of_mem hq)
  · rfl

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example
open Musiclib.Syntax.Analysis.GTTM.SpanPreference.Example (openingHead closingHead alternative)
open Musiclib.Syntax.Analysis.GTTM.SpanContext.Example (largerPhrase dominantHead)

theorem different_beginnings :
    let cs := [largerPhrase]
    let rs := [openingHead, dominantHead]
    Applies cs rs ∧ ¬ Eligible cs openingHead ∧ Eligible cs dominantHead ∧
    (preferBeginning cs rs).map Reading.head = [opening] ∧
    (preferEligible cs rs).map Reading.head = [dominant] := by
  decide +kernel

theorem tied_beginnings :
    let cs := [{ largerPhrase with canBegin := fun a ↦ decide (a = closing) }]
    let rs := [openingHead, closingHead, alternative]
    (preferEligible cs rs).map Reading.head = [closing, closing] ∧
    (preferEligible [largerPhrase] rs).map Reading.head = [opening, closing, closing] ∧
    (preferEligible cs ([] : List (Reading commonTime phrase))).map Reading.head = [] := by
  decide +kernel

theorem directions :
    let z := ofTree timeTree opening closing
    let bad := RegionAttachment.Example.dominantHead
    let left := fun a : Attack ↦ if a = inversion then 1 else 0
    let right := fun a : Attack ↦ if a = dominant then 1 else 0
    leaders z left = [inversion] ∧ leaders z right = [dominant] ∧
    Separates timeTree opening inversion closing ∧ Separates timeTree closing dominant opening ∧
    checkTree timeTree bad opening closing left = true ∧
    checkTree timeTree bad opening closing right = false ∧
    checkTree timeTree prolongTree opening closing right = true := by
  decide +kernel

theorem tied_region :
    let z := ofTree timeTree opening closing
    let score := fun a : Attack ↦ if a = opening then 2 else 0
    let bad := RegionAttachment.Example.dominantHead
    leaders z score = [inversion, dominant] ∧
    RegionAttachment.check timeTree bad opening inversion closing = true ∧
    checkRegion z score timeTree bad = false ∧
    preferTrees z score timeTree [bad, prolongTree, firstRoot] = [prolongTree, firstRoot] ∧
    preferTrees z score timeTree [bad] = [bad] := by
  decide +kernel

theorem empty_region :
    let z := ofTree timeTree opening inversion
    let score := fun _ : Attack ↦ 0
    let ps := [RegionAttachment.Example.dominantHead, prolongTree]
    interior z = [] ∧ leaders z score = [] ∧ checkRegion z score timeTree firstRoot = true ∧
    preferTrees z score timeTree ps = ps ∧ preferTrees z score timeTree [] = [] ∧
    interior (ofTree timeTree opening { closing with tick := 6 }) = [] := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM.RegionCandidates
