import Syntax.Analysis.Preferences

namespace Musiclib.Syntax.Analysis.GTTM
open Musiclib.Core

variable {α : Type} [Preorder α]

abbrev Ranks (score : Attack → α) (p : Tree) : Prop :=
  ∀ e ∈ branches p, score e.child ≤ score e.parent

abbrev BestHeads (score : Attack → α) (p : Tree) : Prop :=
  ∀ sub ∈ spans p, ∀ a ∈ sub.surface, score a ≤ score sub.head

private def fork (s : HeadSide) (l r : Tree) : Branch :=
  match s with
  | .left => ⟨l.head, r.head⟩
  | .right => ⟨r.head, l.head⟩

private theorem fork_eq (s : HeadSide) (l r : Tree) :
    branches (.join s l r) = fork s l r :: (branches l ++ branches r) := by cases s <;> rfl

theorem ranks_iff (score : Attack → α) (p : Tree) : Ranks score p ↔ BestHeads score p := by
  induction p with
  | event a => simp [Ranks, BestHeads, branches, spans, MusicTree.surface, MusicTree.head]
  | join side l r hl hr =>
    have localRank : Ranks score (.join side l r) ↔
        score (fork side l r).child ≤ score (fork side l r).parent ∧
        BestHeads score l ∧ BestHeads score r := by
      rw [← hl, ← hr]
      simp only [Ranks, fork_eq, List.forall_mem_cons, List.forall_mem_append]
    rw [localRank]
    constructor
    · rintro ⟨h, left, right⟩ sub hs a ha
      rw [spans, List.mem_cons, List.mem_append] at hs
      rcases hs with rfl | hs | hs
      · rw [MusicTree.surface, List.mem_append] at ha
        cases side <;> rcases ha with ha | ha
        · exact left _ (whole_span l) a ha
        · exact (right _ (whole_span r) a ha).trans h
        · exact (left _ (whole_span l) a ha).trans h
        · exact right _ (whole_span r) a ha
      · exact left _ hs _ ha
      · exact right _ hs _ ha
    · intro h
      refine ⟨?_, fun t ht ↦ h t (by simp [spans, ht]), fun t ht ↦ h t (by simp [spans, ht])⟩
      cases side with
      | left => exact h _ (whole_span _) _ (List.mem_append_right _ r.head_mem_surface)
      | right => exact h _ (whole_span _) _ (List.mem_append_left _ l.head_mem_surface)

theorem prefersSpan_iff (t p : Tree) : PrefersSpan t p ↔ BestHeads (importance t) p :=
  ranks_iff _ _

theorem prefersSpan_paths (t p : Tree) : PrefersSpan t p ↔
    ∀ a b, Depends (branches p) a b → importance t b ≤ importance t a := by
  refine ⟨fun h _ _ e ↦ importance_le h e, fun h e he ↦ ?_⟩
  exact h _ _ (.step he (.root _))

def weight (ok : Branch → Bool) : Tree → ℕ
  | .event _ => 0
  | .join side l r =>
    (if ok (fork side l r) then (l.surface.length + r.surface.length) ^ 2 else 0) +
      weight ok l + weight ok r

private theorem weight_step (ok : Bool) {w l r a b : ℕ} (hw : 0 < w) (hl : l ≤ a)
    (hr : r ≤ b) : (if ok then w else 0) + l + r ≤ w + a + b ∧
    ((if ok then w else 0) + l + r = w + a + b ↔ ok = true ∧ l = a ∧ r = b) := by
  cases ok <;> simp <;> omega

theorem full_weight (ok : Branch → Bool) (p : Tree) :
    weight ok p ≤ weight (fun _ ↦ true) p ∧
    (weight ok p = weight (fun _ ↦ true) p ↔ ∀ e ∈ branches p, ok e = true) := by
  induction p with
  | event => simp [weight, branches]
  | join side l r hl hr =>
    have h : 0 < (l.surface.length + r.surface.length) ^ 2 := by
      have hlpos := List.length_pos_of_mem l.head_mem_surface
      exact Nat.pow_pos (by omega)
    simp only [weight, fork_eq, List.forall_mem_cons, List.forall_mem_append, ← hl.2, ← hr.2,
      ite_true]
    exact weight_step _ h hl.1 hr.1

def meterTest (m : Meter) (e : Branch) :=
  decide (m.strength e.child.tick ≤ m.strength e.parent.tick)

theorem metrical_stability (m : Meter) (t : Tree) :
    weight (meterTest m) t = weight (fun _ ↦ true) t ↔ PrefersMeter m t := by
  rw [(full_weight _ _).2]
  simpa only [meterTest, decide_eq_true_eq] using (ranks_iff (fun a ↦ m.strength a.tick) t)

theorem joint_stability {d : Duration} {b u : Voice} {g : Group} {m : Meter} {t p : Tree} :
    FourLayers d b u g m t p ∧ PrefersMeter m t ∧ PrefersSpan t p ↔
      Matches d b u g.events ∧ TimeSpan m g t ∧ p.surface = g.events ∧
      weight (meterTest m) t = weight (fun _ ↦ true) t ∧ BestHeads (importance t) p := by
  rw [four_layers_iff, metrical_stability, prefersSpan_iff]
  simp only [and_assoc]

theorem stable_group {d : Duration} {b u : Voice} {g : Group} {m : Meter} {t p : Tree}
    (wf : FourLayers d b u g m t p) (hm : weight (meterTest m) t = weight (fun _ ↦ true) t)
    (hp : BestHeads (importance t) p) {xs : List Attack} (hx : xs ∈ g.parts) :
    ∃ sub ∈ spans t, sub.surface = xs ∧ importance t sub.head ≤ importance t p.head ∧
      ∀ a ∈ xs, m.strength a.tick ≤ m.strength sub.head.tick :=
  group_preferences wf.2.1 wf.2.2 ((metrical_stability _ _).mp hm)
    ((prefersSpan_iff _ _).mpr hp) hx

def Change (mark : Attack → ℕ) (a b c d : Attack) :=
  mark a = mark b ∧ mark b ≠ mark c ∧ mark c = mark d

abbrev MarkedBoundary (slur : Attack → Attack → ℕ) (dynamics articulation : Attack → ℕ)
    (a b c d : Attack) : Prop :=
  BoundaryCue a b c d ∨ LocalMaximum slur a b c d ∨ Change dynamics a b c d ∨
    Change articulation a b c d

theorem unmarked_boundary (a b c d : Attack) :
    MarkedBoundary (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) a b c d ↔
      0 < Group.cueCount a b c d := by
  rw [Group.cueCount_pos]
  simp [MarkedBoundary, LocalMaximum, Change]

def headPosition : Tree → ℕ
  | .event _ => 0
  | .join .left l _ => headPosition l
  | .join .right l r => l.surface.length + headPosition r

theorem head_at_position (t : Tree) : t.surface[headPosition t]? = some t.head := by
  induction t with
  | event => rfl
  | join side l r hl hr =>
    cases side with
    | left =>
      rw [MusicTree.surface, headPosition,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).choose]
      exact hl
    | right =>
      rw [MusicTree.surface, headPosition, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left]
      exact hr

def profile (m : Meter) (xs : List Attack) := xs.map fun a ↦ m.strength a.tick

abbrev MPR1 (m : Meter) (x y : Tree) :=
  x.surface.map Attack.length = y.surface.map Attack.length →
    profile m x.surface = profile m y.surface

abbrev Peak (ps : List ℕ) (i : ℕ) := ∃ n, ps[i]? = some n ∧ ∀ k ∈ ps, k ≤ n

theorem head_peak {m : Meter} {t : Tree} (h : PrefersMeter m t) :
    Peak (profile m t.surface) (headPosition t) := by
  refine ⟨m.strength t.head.tick, ?_, ?_⟩
  · rw [profile, List.getElem?_map, head_at_position]; rfl
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact h _ (whole_span t) _ ha

abbrev TSRPR4 (x y : Tree) :=
  x.surface.map Attack.length = y.surface.map Attack.length → headPosition x = headPosition y

theorem parallel_heads {m : Meter} {x y : Tree} (hp : MPR1 m x y)
    (hx : PrefersMeter m x) (hy : PrefersMeter m y)
    (hu : ∀ i j, Peak (profile m x.surface) i → Peak (profile m x.surface) j → i = j) :
    TSRPR4 x y := by
  intro eq
  apply hu _ _ (head_peak hx)
  rw [hp eq]
  exact head_peak hy

abbrev MPR2 (m : Meter) (g : Group) :=
  ∀ xs ∈ g.parts, ∀ a ∈ xs.head?, m.stride ∣ a.tick

abbrev StrongOn (m : Meter) (xs : List Attack) (mark : Attack → Prop) :=
  ∀ a ∈ xs, mark a → m.stride ∣ a.tick

abbrev MPR3 (m : Meter) (xs : List Attack) := StrongOn m xs (fun _ ↦ True)

abbrev MPR4 (m : Meter) (xs : List Attack) (stress : Attack → Prop) := StrongOn m xs stress

abbrev MPR5 (m : Meter) (xs : List Attack) (duration : Attack → ℕ) :=
  ∀ a ∈ xs, ∀ b ∈ xs, duration a < duration b → m.strength a.tick < m.strength b.tick

theorem mpr5a (m : Meter) (xs : List Attack) : MPR5 m xs Attack.length ↔ PrefersDuration m xs :=
  Iff.rfl

abbrev MPR5f (m : Meter) (xs : List Attack) :=
  ∀ pre a b post, xs = pre ++ a :: b :: post → a.root ≠ b.root → m.stride ∣ b.tick

abbrev MPR6 (m : Meter) (xs : List Attack) (bassEntry : Attack → Prop) :=
  StrongOn m xs bassEntry

abbrev MPR7 (m : Meter) (g : Group) (close : List Attack → Prop) :=
  ∀ xs ∈ g.parts, close xs → ∀ a ∈ xs.getLast?, m.stride ∣ a.tick

abbrev MPR8 (m : Meter) (suspension resolution : Attack) :=
  suspension.tick < resolution.tick ∧ m.strength resolution.tick < m.strength suspension.tick

theorem suspension_conflict {m : Meter} {a b : Attack} (h : MPR8 m a b) :
    ¬ MPR3 m [a, b] ∧ ¬ PrefersMeter m (.join .right (.event a) (.event b)) := by
  constructor
  · intro hm
    have eq := (m.strong_iff _).mpr (hm b (by simp) trivial)
    exact h.2.not_ge ((m.max_strength _).trans eq.ge)
  · intro hm
    exact h.2.not_ge (hm _ (whole_span _) a (by simp [MusicTree.surface]))

def conflicts (m : Meter) (t : Tree) := weight (fun _ ↦ true) t - weight (meterTest m) t

abbrev MPR9 (meters : List Meter) (t : Tree) (m : Meter) :=
  m ∈ meters ∧ ∀ other ∈ meters, conflicts m t ≤ conflicts other t

theorem conflict_free (m : Meter) (t : Tree) : conflicts m t = 0 ↔ PrefersMeter m t := by
  rw [conflicts, Nat.sub_eq_zero_iff_le, ← metrical_stability]
  exact ⟨fun h ↦ le_antisymm (full_weight _ _).1 h, fun eq ↦ eq.ge⟩

theorem least_conflict {meters : List Meter} {t : Tree} {w : Meter}
    (hw : w ∈ meters) (h : PrefersMeter w t) (m : Meter) :
    MPR9 meters t m ↔ m ∈ meters ∧ PrefersMeter m t := by
  rw [← conflict_free] at h ⊢
  refine ⟨fun hm ↦ ⟨hm.1, Nat.eq_zero_of_le_zero ((hm.2 _ hw).trans h.le)⟩, ?_⟩
  rintro ⟨hm, eq⟩
  exact ⟨hm, fun _ _ ↦ eq.le.trans (Nat.zero_le _)⟩

def MPR10 : Meter → Prop
  | .pulse => True
  | .duple m => MPR10 m
  | .triple _ => False

theorem binary_stride (m : Meter) : 2 ^ m.level ≤ m.stride ∧
    (MPR10 m ↔ m.stride = 2 ^ m.level) := by
  induction m with
  | pulse => simp [MPR10, Meter.level, Meter.stride]
  | duple m ih =>
    simp only [MPR10, Meter.level, Meter.stride, pow_succ, ih.2]
    omega
  | triple m ih =>
    have h := m.stride_pos
    have bound := ih.1
    have strict : 2 ^ m.level * 2 < m.stride * 3 := by omega
    simp only [MPR10, Meter.level, Meter.stride, pow_succ]
    exact ⟨strict.le, iff_of_false id (ne_of_gt strict)⟩

theorem all_strong {m : Meter} {g : Group} (h : MPR3 m g.events)
    (stress bassEntry : Attack → Prop) (close : List Attack → Prop) :
    MPR2 m g ∧ MPR4 m g.events stress ∧ MPR5f m g.events ∧ MPR6 m g.events bassEntry ∧
      MPR7 m g close := by
  have part {xs : List Attack} (hx : xs ∈ g.parts) {a : Attack} (ha : a ∈ xs) :
      m.stride ∣ a.tick := by
    obtain ⟨pre, post, e⟩ := g.contiguous hx
    exact h a (by simp [e, ha]) trivial
  refine ⟨fun xs hx a ha ↦ part hx (List.mem_of_mem_head? ha), fun a ha _ ↦ h _ ha trivial,
    ?_, fun a ha _ ↦ h _ ha trivial, fun xs hx _ a ha ↦ part hx (List.mem_of_mem_getLast? ha)⟩
  intro pre a b post eq _
  exact h b (by simp [eq]) trivial

abbrev TSRPR2 (harmony : Attack → ℕ) := BestHeads harmony
abbrev TSRPR3a := BestHeads (fun a ↦ a.melody.chromatic)
abbrev TSRPR3b := BestHeads (fun a ↦ -a.bass.chromatic)
abbrev TSRPR6b (progression : Attack → ℕ) := BestHeads progression

def CadencedGroup (pattern : List Attack → Prop) (closes : List Attack → List Attack → Prop)
    (parent : List Attack) :=
  ∃ pre tail, pre ≠ [] ∧ parent = pre ++ tail ∧ 2 ≤ tail.length ∧ pattern tail ∧ closes parent tail

abbrev TSRPR8 (t : Tree) := headPosition t = 0
abbrev TSRPR9 (t : Tree) := headPosition t + 1 = t.surface.length

theorem inherited_head (s : HeadSide) (l r : Tree) :
    (MusicTree.join s l r).head = l.head ∨ (MusicTree.join s l r).head = r.head := by
  cases s <;> simp [MusicTree.head]

theorem segment_head {g : Group} {m : Meter} {t : Tree} (h : TimeSpan m g t)
    {xs : List Attack} (hx : xs ∈ segments m g) :
    ∃ sub ∈ spans t, sub.surface = xs ∧ xs[headPosition sub]? = some sub.head := by
  obtain ⟨sub, hs, rfl⟩ := List.mem_map.mp (h.2 xs hx)
  exact ⟨sub, hs, rfl, head_at_position sub⟩

namespace Yamakawa

abbrev TSRWFR4 (t : Tree) := ∀ sub ∈ spans t, sub.surface.length = 2 → TSRPR9 sub

theorem two_leaves (s : HeadSide) (a b : Attack) :
    TSRWFR4 (.join s (.event a) (.event b)) ↔ s = .right := by
  cases s <;> simp [TSRWFR4, spans, MusicTree.surface, TSRPR9, headPosition]

end Yamakawa

theorem cadential_head {m : Meter} {g : Group} {t : Tree}
    {pattern : List Attack → Prop} {closes : List Attack → List Attack → Prop}
    (hm : MPR7 m g (CadencedGroup pattern closes)) (hg : t.surface ∈ g.parts)
    (hc : CadencedGroup pattern closes t.surface) (ht : TSRPR9 t) :
    m.stride ∣ t.head.tick ∧ ¬ TSRPR8 t := by
  have he : t.surface.getLast? = some t.head := by
    rw [List.getLast?_eq_getElem?, ← ht, Nat.add_sub_cancel]
    exact head_at_position t
  refine ⟨hm _ hg hc _ he, ?_⟩
  obtain ⟨pre, tail, _, eq, hlen, _⟩ := hc
  rw [TSRPR9, eq, List.length_append] at ht
  unfold TSRPR8
  omega

theorem endpoint_iff (t : Tree) : TSRPR8 t ∧ TSRPR9 t ↔ t.surface.length = 1 := by
  have h := (List.getElem?_eq_some_iff.mp (head_at_position t)).choose
  unfold TSRPR8 TSRPR9
  omega

theorem register_extremes {t : Tree} (hi : TSRPR3a t) (lo : TSRPR3b t) {sub : Tree}
    (hs : sub ∈ spans t) {a : Attack} (ha : a ∈ sub.surface) :
    a.melody.chromatic - a.bass.chromatic ≤
      sub.head.melody.chromatic - sub.head.bass.chromatic := by
  have h₁ : a.melody.chromatic ≤ sub.head.melody.chromatic := hi _ hs _ ha
  have h₂ : -a.bass.chromatic ≤ -sub.head.bass.chromatic := lo _ hs _ ha
  omega

def numberLeaves : Tree → ℕ → Tree
  | .event a, i => .event { a with tick := i }
  | .join s l r, i => .join s (numberLeaves l i) (numberLeaves r (i + l.surface.length))

theorem numbered_order (p : Tree) (i : ℕ) : Ordered (numberLeaves p i) ∧
    ∀ a ∈ (numberLeaves p i).surface, i ≤ a.tick ∧ a.tick < i + p.surface.length := by
  induction p generalizing i with
  | event a => simp [numberLeaves, Ordered, MusicTree.surface]
  | join side l r hl hr =>
    obtain ⟨ol, bl⟩ := hl i
    obtain ⟨oright, br⟩ := hr (i + l.surface.length)
    rw [Ordered, numberLeaves, MusicTree.surface, List.pairwise_append]
    refine ⟨⟨ol, oright, fun a ha b hb ↦ (bl a ha).2.trans_le (br b hb).1⟩, ?_⟩
    intro a ha
    rw [MusicTree.surface, List.length_append]
    rcases List.mem_append.mp ha with ha | ha
    · have h := bl a ha
      omega
    · have h := br a ha
      omega

theorem numbered_projective (p : Tree) (i : ℕ) :
    Projective (numberLeaves p i).surface (branches (numberLeaves p i)) :=
  projective_of_ordered _ (numbered_order p i).1

theorem numbered_locations (p : Tree) (i : ℕ) :
    (numberLeaves p i).surface = p.surface.zipWith (fun a k ↦ { a with tick := k })
      (List.range' i p.surface.length) := by
  induction p generalizing i with
  | event a => rfl
  | join side l r hl hr =>
    simp only [numberLeaves, MusicTree.surface, hl, hr, List.length_append]
    rw [← List.range'_append, List.zipWith_append] <;> simp

namespace Example

theorem time_span_choice :
    TimeSpan commonTime phrase timeTree ∧ ¬ Yamakawa.TSRWFR4 timeTree ∧
    Yamakawa.TSRWFR4 cadence ∧ MPR8 commonTime opening inversion ∧
    MPR9 [commonTime, .triple .pulse] cadence commonTime ∧
    ¬ MPR9 [commonTime, .triple .pulse] cadence (.triple .pulse) := by
  decide +kernel

theorem independent_preference :
    FourLayers 1 bass upper phrase commonTime timeTree firstRoot ∧
    PrefersMeter commonTime timeTree ∧ ¬ PrefersSpan timeTree firstRoot ∧
    FourLayers 1 bass upper phrase commonTime timeTree prolongTree ∧
    PrefersSpan timeTree prolongTree := by
  exact ⟨four_layers_iff.mpr ⟨score_match, full_analysis.2.1, rfl⟩, metrical_choice.1,
    span_preference.2, full_analysis, span_preference.1⟩

private def quartet (i j k l : ℕ) : Tree :=
  .join .left
    (.join .left (.event { opening with tick := i }) (.event { inversion with tick := j }))
    (.join .left (.event { dominant with tick := k }) (.event { closing with tick := l }))

theorem parallel_tie :
    let x := firstSpan
    let y : Tree := .join .right (.event opening) (.event inversion)
    MPR1 .pulse x y ∧ PrefersMeter .pulse x ∧ PrefersMeter .pulse y ∧ ¬ TSRPR4 x y ∧
      TSRPR3a y ∧ ¬ TSRPR3b y ∧ TSRPR3b x ∧ ¬ TSRPR3a x := by decide +kernel

theorem tied_order :
    let t := quartet 0 0 0 0
    let u := quartet 0 2 1 3
    WeakOrdered t ∧ ¬ Ordered t ∧ Projective t.surface (branches t) ∧
      numberLeaves t 0 = quartet 0 1 2 3 ∧ ¬ Projective u.surface (branches u) := by
  dsimp only
  exact ⟨by decide, by decide, projective_of_weak _ (by decide), rfl, by decide +kernel⟩

end Example
end Musiclib.Syntax.Analysis.GTTM
