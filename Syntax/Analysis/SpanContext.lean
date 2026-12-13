import Syntax.Analysis.SpanPreference

namespace Musiclib.Syntax.Analysis.GTTM.SpanContext
open Musiclib.Core SpanPreference

variable {m : Meter} {g : Group}

def best (score : Attack → ℕ) (rs : List (Reading m g)) :=
  rs.filter fun r ↦ decide (∀ s ∈ rs, score s.head ≤ score r.head)

theorem best_iff (score : Attack → ℕ) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ best score rs ↔ r ∈ rs ∧ ∀ s ∈ rs, score s.head ≤ score r.head := by
  simp [best]

theorem recursive_best {score : Attack → ℕ} {rs : List (Reading m g)} {r : Reading m g}
    (hr : r ∈ rs) (h : TSRPR2 score r.time) : r ∈ best score rs := by
  refine (best_iff _ _ _).mpr ⟨hr, ?_⟩
  intro s _
  apply h r.time (whole_span r.time) s.head
  rw [r.timed.1]
  exact in_group s

theorem best_nonempty (score : Attack → ℕ) (rs : List (Reading m g)) :
    best score rs ≠ [] ↔ rs ≠ [] := by
  classical
  constructor
  · rintro h rfl
    exact h rfl
  intro h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rs h
  obtain ⟨y, hy, top⟩ := rs.toFinset.exists_max_image (fun r ↦ score r.head)
    ⟨x, List.mem_toFinset.mpr hx⟩
  exact List.ne_nil_of_mem ((best_iff score rs y).mpr
    ⟨List.mem_toFinset.mp hy, fun s hs ↦ top s (List.mem_toFinset.mpr hs)⟩)

theorem tied {score : Attack → ℕ} {rs : List (Reading m g)} {r s : Reading m g}
    (hr : r ∈ rs) (hs : s ∈ rs) (eq : score r.head = score s.head) :
    r ∈ best score rs ↔ s ∈ best score rs := by
  rw [best_iff, best_iff, eq]
  exact ⟨fun h ↦ ⟨hs, h.2⟩, fun h ↦ ⟨hr, h.2⟩⟩

structure Harmony where
  consonance : Attack → ℕ
  tonic : PitchClass12
  affinity : PitchClass12 → Attack → ℕ

abbrev TSRPR2a (k : Harmony) (rs : List (Reading m g)) := best k.consonance rs

abbrev TSRPR2b (k : Harmony) (rs : List (Reading m g)) := best (k.affinity k.tonic) rs

def common (k : Harmony) (rs : List (Reading m g)) :=
  (TSRPR2a k rs).filter fun r ↦ decide (∀ s ∈ rs,
    k.affinity k.tonic s.head ≤ k.affinity k.tonic r.head)

theorem common_iff (k : Harmony) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ common k rs ↔ r ∈ TSRPR2a k rs ∧ r ∈ TSRPR2b k rs := by
  rw [common, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨h.1, (best_iff _ _ _).mpr ⟨((best_iff _ _ _).mp h.1).1, h.2⟩⟩,
    fun h ↦ ⟨h.1, ((best_iff _ _ _).mp h.2).2⟩⟩

theorem conflict_iff (k : Harmony) (rs : List (Reading m g)) :
    common k rs = [] ↔ ∀ r ∈ TSRPR2a k rs,
      ∃ s ∈ rs, k.affinity k.tonic r.head < k.affinity k.tonic s.head := by
  constructor
  · intro empty r hr
    by_contra h
    have hc := (common_iff k rs r).mpr ⟨hr, (best_iff _ _ _).mpr
      ⟨((best_iff _ _ _).mp hr).1, fun s hs ↦ le_of_not_gt fun gt ↦ h ⟨s, hs, gt⟩⟩⟩
    rw [empty] at hc
    contradiction
  · intro h
    by_contra ne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨ha, hb⟩ := (common_iff _ _ _).mp hr
    obtain ⟨s, hs, gt⟩ := h r ha
    exact gt.not_ge (((best_iff _ _ _).mp hb).2 s hs)

theorem sum_iff {k : Harmony} {rs : List (Reading m g)} {w : Reading m g}
    (hw : w ∈ common k rs) (r : Reading m g) :
    r ∈ best (fun a ↦ k.consonance a + k.affinity k.tonic a) rs ↔ r ∈ common k rs := by
  rw [common_iff, TSRPR2a, TSRPR2b, best_iff, best_iff] at hw
  rw [best_iff, common_iff, TSRPR2a, TSRPR2b, best_iff, best_iff]
  constructor
  · rintro ⟨hr, top⟩
    have both := top w hw.1.1
    have a := hw.1.2 r hr
    have b := hw.2.2 r hr
    refine ⟨⟨hr, ?_⟩, hr, ?_⟩
    · intro s hs
      have := hw.1.2 s hs
      omega
    · intro s hs
      have := hw.2.2 s hs
      omega
  · rintro ⟨⟨hr, a⟩, _, b⟩
    exact ⟨hr, fun s hs ↦ Nat.add_le_add (a s hs) (b s hs)⟩

structure Frame where
  larger : Group
  pre : List Attack
  post : List Attack
  canBegin : Attack → Bool

abbrev Applies (cs : List Frame) (rs : List (Reading m g)) : Prop :=
  ∃ c ∈ cs, c.larger.events = c.pre ++ g.events ++ c.post ∧
    g.events.length < c.larger.events.length ∧ ∃ r ∈ rs, c.canBegin r.head = true

def nearest (rs : List (Reading m g)) :=
  rs.filter fun r ↦ decide (∀ s ∈ rs, headPosition r.time ≤ headPosition s.time)

theorem nearest_iff (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ nearest rs ↔ r ∈ rs ∧ ∀ s ∈ rs, headPosition r.time ≤ headPosition s.time := by
  simp [nearest]

theorem nearest_nonempty (rs : List (Reading m g)) : nearest rs ≠ [] ↔ rs ≠ [] := by
  classical
  constructor
  · rintro h rfl
    exact h rfl
  intro h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rs h
  obtain ⟨y, hy, low⟩ := rs.toFinset.exists_min_image (fun r ↦ headPosition r.time)
    ⟨x, List.mem_toFinset.mpr hx⟩
  exact List.ne_nil_of_mem ((nearest_iff rs y).mpr
    ⟨List.mem_toFinset.mp hy, fun s hs ↦ low s (List.mem_toFinset.mpr hs)⟩)

def preferBeginning (cs : List Frame) (rs : List (Reading m g)) :=
  if Applies cs rs then nearest rs else rs

theorem eight_idle {cs : List Frame} {rs : List (Reading m g)} (h : ¬ Applies cs rs) :
    preferBeginning cs rs = rs := by
  simp [preferBeginning, h]

theorem eight_iff (cs : List Frame) (rs : List (Reading m g)) (r : Reading m g) :
    r ∈ preferBeginning cs rs ↔ r ∈ rs ∧
      (Applies cs rs → ∀ s ∈ rs, headPosition r.time ≤ headPosition s.time) := by
  by_cases h : Applies cs rs <;> simp [preferBeginning, h, nearest_iff]

theorem eight_nonempty (cs : List Frame) (rs : List (Reading m g)) :
    preferBeginning cs rs ≠ [] ↔ rs ≠ [] := by
  unfold preferBeginning
  split
  · exact nearest_nonempty rs
  · rfl

theorem eight_tied {cs : List Frame} {rs : List (Reading m g)} {r s : Reading m g}
    (hr : r ∈ rs) (hs : s ∈ rs) (eq : headPosition r.time = headPosition s.time) :
    r ∈ preferBeginning cs rs ↔ s ∈ preferBeginning cs rs := by
  rw [eight_iff, eight_iff, eq]
  exact ⟨fun h ↦ ⟨hs, h.2⟩, fun h ↦ ⟨hr, h.2⟩⟩

theorem eight_endpoint {cs : List Frame} {rs : List (Reading m g)} (h : Applies cs rs)
    (first : ∃ s ∈ rs, TSRPR8 s.time) (r : Reading m g) :
    r ∈ preferBeginning cs rs ↔ r ∈ rs ∧ TSRPR8 r.time := by
  rw [eight_iff]
  obtain ⟨s, hs, eq⟩ := first
  constructor
  · rintro ⟨hr, low⟩
    exact ⟨hr, Nat.eq_zero_of_le_zero (le_trans (low h s hs) (le_of_eq eq))⟩
  · rintro ⟨hr, zero⟩
    exact ⟨hr, fun _ _ _ ↦ le_trans (le_of_eq zero) (Nat.zero_le _)⟩

structure Piece where
  whole : Group
  beginning : Attack → Bool
  ending : Attack → Bool

def preferEnding (p : Piece) (rs : List (Reading m p.whole)) :=
  rs.filter fun r ↦ decide (∀ s ∈ rs, p.ending s.head = true →
    p.beginning r.head = true → p.ending r.head = true)

theorem nine_iff (p : Piece) (rs : List (Reading m p.whole)) (r : Reading m p.whole) :
    r ∈ preferEnding p rs ↔ r ∈ rs ∧ ((∃ s ∈ rs, p.ending s.head = true) →
      p.beginning r.head = true → p.ending r.head = true) := by
  rw [preferEnding, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun ⟨s, hs, e⟩ ↦ h s hs e⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, fun s hs e ↦ h ⟨s, hs, e⟩⟩⟩

theorem nine_idle_iff (p : Piece) (rs : List (Reading m p.whole)) :
    preferEnding p rs = rs ↔ ((∃ s ∈ rs, p.ending s.head = true) →
      ∀ r ∈ rs, p.beginning r.head = true → p.ending r.head = true) := by
  constructor
  · intro eq he r hr
    have ok : r ∈ preferEnding p rs := by rw [eq]; exact hr
    exact ((nine_iff p rs r).mp ok).2 he
  · intro h
    apply List.filter_eq_self.mpr
    intro r hr
    apply decide_eq_true
    exact fun s hs e ↦ h ⟨s, hs, e⟩ r hr

theorem nine_nonempty (p : Piece) (rs : List (Reading m p.whole)) :
    preferEnding p rs ≠ [] ↔ rs ≠ [] := by
  by_cases h : ∃ s ∈ rs, p.ending s.head = true
  · obtain ⟨s, hs, ok⟩ := h
    exact iff_of_true (List.ne_nil_of_mem ((nine_iff p rs s).mpr ⟨hs, fun _ _ ↦ ok⟩))
      (List.ne_nil_of_mem hs)
  · rw [(nine_idle_iff p rs).mpr (fun he ↦ (h he).elim)]

theorem nine_tied {p : Piece} {rs : List (Reading m p.whole)} {r s : Reading m p.whole}
    (hr : r ∈ rs) (hs : s ∈ rs) (b : p.beginning r.head = p.beginning s.head)
    (e : p.ending r.head = p.ending s.head) :
    r ∈ preferEnding p rs ↔ s ∈ preferEnding p rs := by
  rw [nine_iff, nine_iff, b, e]
  exact ⟨fun h ↦ ⟨hs, h.2⟩, fun h ↦ ⟨hr, h.2⟩⟩

theorem nine_pair {p : Piece} {rs : List (Reading m p.whole)} {r s : Reading m p.whole}
    (hr : r ∈ rs) (hs : s ∈ rs) (b : p.beginning r.head = true) (e : p.ending s.head = true) :
    s ∈ preferEnding p rs ∧ (r ∈ preferEnding p rs ↔ p.ending r.head = true) := by
  refine ⟨(nine_iff p rs s).mpr ⟨hs, fun _ _ ↦ e⟩, ?_⟩
  exact ⟨fun h ↦ ((nine_iff p rs r).mp h).2 ⟨s, hs, e⟩ b,
    fun ok ↦ (nine_iff p rs r).mpr ⟨hr, fun _ _ ↦ ok⟩⟩

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example
open Musiclib.Syntax.Analysis.GTTM.SpanPreference.Example (openingHead closingHead alternative)

def dominantHead : Reading commonTime phrase :=
  ⟨.join .right firstSpan (.join .left (.event dominant) (.event closing)),
    prolongTree, by decide +kernel, full_analysis.2.2⟩

def octaveScore (tonic : PitchClass12) : Harmony where
  consonance a := if a.melody.chromatic = a.bass.chromatic + 12 then 1 else 0
  tonic := tonic
  affinity t a := if a.root = t then 1 else 0

theorem contrary :
    let rs := [dominantHead, closingHead]
    let k := octaveScore 7
    (TSRPR2a k rs).map Reading.head = [closing] ∧
    (TSRPR2b k rs).map Reading.head = [dominant] ∧
    (common k rs).map Reading.head = [] ∧
    (best (fun a ↦ k.consonance a + k.affinity k.tonic a) rs).map Reading.head =
      [dominant, closing] := by
  decide +kernel

theorem concord :
    let rs := [dominantHead, closingHead, alternative]
    (common (octaveScore 0) rs).map Reading.head = [closing, closing] := by
  decide +kernel

def largerPhrase : Frame where
  larger := .split phrase (.block { closing with tick := 7 } [])
  pre := []
  post := [{ closing with tick := 7 }]
  canBegin a := decide (a = dominant)

theorem relative_position :
    let rs := [closingHead, dominantHead]
    Applies [largerPhrase] rs ∧ ¬ TSRPR8 dominantHead.time ∧
    (preferBeginning [largerPhrase] rs).map Reading.head = [dominant] := by
  decide +kernel

theorem inactive :
    let rs := [closingHead, dominantHead]
    let equalGroup := { largerPhrase with larger := phrase, post := [] }
    let misplaced := { largerPhrase with pre := [opening] }
    let unrelated := { largerPhrase with canBegin := fun a ↦ decide (a = opening) }
    let cs := [equalGroup, misplaced, unrelated]
    ¬ Applies cs rs ∧
    (preferBeginning cs rs).map Reading.head = [closing, dominant] := by
  decide +kernel

def miniature (b e : Attack) : Piece :=
  ⟨phrase, fun a ↦ decide (a = b), fun a ↦ decide (a = e)⟩

theorem structural_ending :
    let rs := [openingHead, dominantHead, closingHead]
    ¬ TSRPR9 dominantHead.time ∧ TSRPR9 closingHead.time ∧
    (preferEnding (miniature opening dominant) [openingHead, dominantHead]).map Reading.head =
      [dominant] ∧
    (preferEnding (miniature opening dominant) rs).map Reading.head = [dominant, closing] ∧
    (preferEnding (miniature opening closing) rs).map Reading.head = [dominant, closing] := by
  decide +kernel

theorem roles :
    let rs := [openingHead, closingHead, alternative]
    (preferEnding (miniature opening closing) rs).map Reading.head = [closing, closing] ∧
    (preferEnding (miniature opening dominant) rs).map Reading.head =
      [opening, closing, closing] ∧
    (preferEnding (miniature opening opening) rs).map Reading.head =
      [opening, closing, closing] := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM.SpanContext
