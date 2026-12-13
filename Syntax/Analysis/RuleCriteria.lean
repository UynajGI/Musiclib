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

namespace Whitehorne

def choices (child : Attack) (parents : List Attack) : List Branch :=
  parents.map fun a ↦ ⟨a, child⟩

def localScore (sub : Tree) (e : Branch) : ℕ := if e.parent ∈ sub.surface then 1 else 0

abbrev PRPR2 (sub : Tree) (xs : List Branch) := maxima xs (localScore sub)

abbrev PRPR4 (stable : Attack → ℕ) (xs : List Branch) :=
  maxima xs (fun e ↦ stable e.parent)

theorem local_parent {t sub : Tree} {a b : Attack} {parents : List Attack}
    (hs : sub ∈ spans t) (ha : a ∈ sub.surface) (hb : b ∈ parents)
    (h : ∃ x ∈ parents, x ∈ sub.surface) :
    (⟨b, a⟩ ∈ PRPR2 sub (choices a parents) ↔ b ∈ sub.surface) ∧
    (⟨b, a⟩ ∈ PRPR2 sub (choices a parents) →
      ∃ s ∈ spans t, a ∈ s.surface ∧ b ∈ s.surface) := by
  have eq : ⟨b, a⟩ ∈ PRPR2 sub (choices a parents) ↔ b ∈ sub.surface := by
    rw [PRPR2, mem_maxima]
    obtain ⟨x, hx, hxs⟩ := h
    constructor
    · intro he
      have bound := he.2 ⟨x, a⟩ (List.mem_map_of_mem hx)
      by_contra hn
      simp [localScore, hxs, hn] at bound
    · intro hm
      refine ⟨List.mem_map_of_mem hb, fun e _ ↦ ?_⟩
      simp [localScore, hm]
      split <;> decide
  exact ⟨eq, fun he ↦ ⟨sub, hs, ha, eq.mp he⟩⟩

theorem no_local_parent {sub : Tree} {a : Attack} {parents : List Attack}
    (h : ∀ x ∈ parents, x ∉ sub.surface) : PRPR2 sub (choices a parents) = choices a parents := by
  apply List.filter_eq_self.mpr
  intro e _
  apply decide_eq_true
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  simp [localScore, h x hx]

theorem more_stable {stable : Attack → ℕ} {a b : Attack} (h : stable b < stable a) (c : Attack) :
    PRPR4 stable (choices c [a, b]) = [⟨a, c⟩] := by
  simp [PRPR4, maxima, choices, h.le, h.not_ge]

theorem stable_local {sub : Tree} {xs : List Branch} {stable : Attack → ℕ} {e : Branch}
    (hl : e ∈ PRPR2 sub xs) (hs : e ∈ PRPR4 stable xs) (b : Branch) :
    b ∈ maxima xs (fun f ↦ localScore sub f + stable f.parent) ↔
      b ∈ PRPR2 sub xs ∧ b ∈ PRPR4 stable xs :=
  maxima_sum hl hs b

def commonTones (tones : Attack → Finset PitchClass12) (e : Branch) :=
  (tones e.parent ∩ tones e.child).card

def melodicStep (e : Branch) := (e.child.melody.chromatic - e.parent.melody.chromatic).natAbs

def ascendingFifths (a b : Attack) := ((7 : PitchClass12) * (b.root - a.root)).val

def fifthStep (e : Branch) :=
  min (ascendingFifths e.parent e.child) (ascendingFifths e.child e.parent)

theorem fifth_coordinate (a b : PitchClass12) : 7 * (7 * (b - a)) = b - a := by
  rw [← mul_assoc, show (7 : PitchClass12) * 7 = 1 by decide, one_mul]

abbrev FollowsDirection (asc : Attack → Attack → Prop) (e : Branch) :=
  e.parent.tick ≠ e.child.tick ∧ asc e.parent e.child

abbrev melodicDirection := FollowsDirection (fun a b ↦ a.melody.chromatic < b.melody.chromatic)

abbrev harmonicDirection := FollowsDirection (fun a b ↦ ascendingFifths a b < ascendingFifths b a)

abbrev PRPR3 (tones : Attack → Finset PitchClass12) (preferred other : Branch) :=
  other.stability ≤ preferred.stability ∧ commonTones tones other ≤ commonTones tones preferred ∧
  melodicStep preferred ≤ melodicStep other ∧
  (melodicDirection other → melodicDirection preferred) ∧
  fifthStep preferred ≤ fifthStep other ∧ (harmonicDirection other → harmonicDirection preferred)

theorem reversed_distances (tones : Attack → Finset PitchClass12) (a b : Attack) :
    commonTones tones ⟨a, b⟩ = commonTones tones ⟨b, a⟩ ∧
    melodicStep ⟨a, b⟩ = melodicStep ⟨b, a⟩ ∧ fifthStep ⟨a, b⟩ = fifthStep ⟨b, a⟩ := by
  refine ⟨congrArg Finset.card (Finset.inter_comm _ _), ?_, min_comm _ _⟩
  simp only [melodicStep]
  rw [← neg_sub, Int.natAbs_neg]

def shape : Tree → MusicTree Unit
  | .event _ => .event ()
  | .join side l r => .join side (shape l) (shape r)

abbrev PRPR5 (x y : Tree) :=
  x.surface.map Attack.length = y.surface.map Attack.length → shape x = shape y

theorem same_shape {x y : Tree} (h : shape x = shape y) :
    x.surface.length = y.surface.length ∧ headPosition x = headPosition y := by
  induction x generalizing y with
  | event => cases y <;> simp [shape, MusicTree.surface, headPosition] at h ⊢
  | join side l r hl hr =>
    cases y with
    | event => simp [shape] at h
    | join side2 u v =>
      obtain ⟨rfl, hu, hv⟩ := MusicTree.join.inj h
      obtain ⟨lu, pu⟩ := hl hu
      obtain ⟨rv, pv⟩ := hr hv
      cases side <;> simp [MusicTree.surface, headPosition, lu, pu, rv, pv]

theorem parallel_positions {x y : Tree} (h : PRPR5 x y) : TSRPR4 x y :=
  fun eq ↦ (same_shape (h eq)).2

private def leafTrees : List Attack → List Tree
  | [a] => [.event a]
  | _ => []

private theorem mem_leafTrees (xs : List Attack) (t : Tree) :
    t ∈ leafTrees xs ↔ ∃ a, xs = [a] ∧ t = .event a := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [leafTrees]

private def treesAt : ℕ → List Attack → List Tree
  | 0, _ => []
  | n + 1, xs => leafTrees xs ++ (List.range (xs.length - 1)).flatMap fun i ↦
    (treesAt n (xs.take (i + 1))).flatMap fun l ↦
    (treesAt n (xs.drop (i + 1))).flatMap fun r ↦ [.join .left l r, .join .right l r]

private theorem mem_treesAt {n : ℕ} {xs : List Attack} {t : Tree} (bound : xs.length ≤ n) :
    t ∈ treesAt n xs ↔ t.surface = xs := by
  induction n generalizing t xs with
  | zero =>
    have ht := List.length_pos_of_mem t.head_mem_surface
    simp only [treesAt, List.not_mem_nil, false_iff]
    rintro rfl
    omega
  | succ n ih =>
    rw [treesAt, List.mem_append, mem_leafTrees]
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨a, rfl, rfl⟩ | ⟨i, hi, l, hl, r, hr, ht⟩)
      · rfl
      have left := (ih (t := l) (xs := xs.take (i + 1)) (by rw [List.length_take]; omega)).mp hl
      have right := (ih (t := r) (xs := xs.drop (i + 1)) (by rw [List.length_drop]; omega)).mp hr
      rcases ht with rfl | rfl <;> simp [MusicTree.surface, left, right]
    · rintro rfl
      cases t with
      | event a => exact Or.inl ⟨a, rfl, rfl⟩
      | join s l r =>
        have hl := List.length_pos_of_mem l.head_mem_surface
        have hr := List.length_pos_of_mem r.head_mem_surface
        simp only [MusicTree.surface, List.length_append] at bound ⊢
        refine Or.inr ⟨l.surface.length - 1, by omega, l, ?_, r, ?_, ?_⟩
        · rw [Nat.sub_add_cancel hl, List.take_left]
          exact (ih (by omega)).mpr rfl
        · rw [Nat.sub_add_cancel hl, List.drop_left]
          exact (ih (by omega)).mpr rfl
        · cases s <;> simp

def rooted (a : Attack) (xs : List Attack) : List Tree :=
  (treesAt xs.length xs).filter fun t ↦ decide (t.head = a)

theorem mem_rooted (a : Attack) (xs : List Attack) (t : Tree) :
    t ∈ rooted a xs ↔ t.surface = xs ∧ t.head = a := by
  simp only [rooted, List.mem_filter, mem_treesAt le_rfl, decide_eq_true_eq]

def hierarchy (t : Tree) : Finset (ℕ × ℕ) :=
  ((branches t).map fun e ↦ (e.parent.tick, e.child.tick)).toFinset

theorem same_hierarchy (a b c d : Attack) :
    let x : Tree := .join .left (.event a)
      (.join .left (.join .right (.event b) (.event c)) (.event d))
    let y : Tree := .join .left (.event a)
      (.join .right (.event b) (.join .left (.event c) (.event d)))
    x ≠ y ∧ hierarchy x = hierarchy y := by
  dsimp only
  refine ⟨by simp, ?_⟩
  ext p
  simp [hierarchy, branches, MusicTree.head, or_comm]

namespace Figures

def tonic (i : ℕ) : Attack := ⟨i, 1, ⟨.C, 0, 4⟩, ⟨.C, 0, 5⟩, 0⟩
def firstInversion (i : ℕ) : Attack := ⟨i, 1, ⟨.E, 0, 4⟩, ⟨.E, 0, 5⟩, 0⟩
def secondInversion : Attack := ⟨1, 1, ⟨.G, 0, 4⟩, ⟨.G, 0, 5⟩, 0⟩

def tones8 (a : Attack) : Finset PitchClass12 :=
  match a.tick with
  | 0 => {0, 4, 7}
  | 1 => {0, 4, 9}
  | 2 => {0, 5, 9}
  | 3 => {2, 5, 9, 0}
  | _ => ∅

theorem figure8 :
    let a := tonic 0
    let b := { tonic 1 with root := 9 }
    let c := { tonic 2 with root := 5 }
    let d := { tonic 3 with root := 2, bass := ⟨.D, 0, 4⟩ }
    tones8 a ∩ tones8 b = {0, 4} ∧ tones8 b ∩ tones8 c = {9, 0} ∧
      tones8 c ∩ tones8 d = {5, 9, 0} ∧
      [⟨a, b⟩, ⟨b, c⟩, ⟨c, d⟩].map (commonTones tones8) = [2, 2, 3] := by
  decide +kernel

theorem figure12 {stable : Attack → ℕ}
    (hb : stable secondInversion < stable (tonic 0))
    (hc : stable (firstInversion 2) < stable (tonic 0)) :
    let a := tonic 0
    let b := secondInversion
    let c := firstInversion 2
    let t : Tree := .join .left (.join .left (.event a) (.event b)) (.event c)
    connection b c = .weak ∧ branches t = [⟨a, c⟩, ⟨a, b⟩] ∧
      PRPR4 stable (choices b [a, c]) = [⟨a, b⟩] ∧ PRPR4 stable (choices c [a, b]) = [⟨a, c⟩] := by
  dsimp only
  exact ⟨by decide, rfl, more_stable hc _, more_stable hb _⟩

def finalPair : Tree := .join .left (.event (firstInversion 2)) (.event (firstInversion 3))
def chosen : Tree := .join .left (.join .left (.event (tonic 0)) (.event (tonic 1))) finalPair
def rejected : Tree := .join .left (.event (tonic 0)) (.join .left (.event (tonic 1)) finalPair)

theorem figure13 :
    chosen.surface = rejected.surface ∧ chosen.surface.map (importance chosen) = [3, 1, 2, 1] ∧
      PrefersSpan chosen chosen ∧ ¬ PrefersSpan chosen rejected ∧
      (branches chosen).map Branch.stability = [1, 2, 2] ∧
      (branches rejected).map Branch.stability = [2, 1, 2] := by
  decide +kernel

theorem twelve :
    let ts := rooted (tonic 0) chosen.surface
    ts.toFinset.card = 13 ∧ (ts.map hierarchy).toFinset.card = 12 := by
  decide +kernel

end Figures
end Whitehorne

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

open Whitehorne

theorem direction_conflict (tones : Attack → Finset PitchClass12) :
    let r : Branch := ⟨opening, dominant⟩
    let l : Branch := ⟨dominant, opening⟩
    fifthStep r = 1 ∧ harmonicDirection r ∧ ¬ harmonicDirection l ∧
      r.stability < l.stability ∧ ¬ PRPR3 tones r l ∧ ¬ PRPR3 tones l r := by
  dsimp only
  have h : harmonicDirection ⟨opening, dominant⟩ := by decide +kernel
  have hn : ¬ harmonicDirection ⟨dominant, opening⟩ := by decide +kernel
  have hs : Branch.stability ⟨opening, dominant⟩ < Branch.stability ⟨dominant, opening⟩ := by
    decide +kernel
  exact ⟨by decide +kernel, h, hn, hs, fun hp ↦ hs.not_ge hp.1, fun hp ↦ hn (hp.2.2.2.2.2 h)⟩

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

namespace Interaction

def links (t : Tree) (l r : Attack) : List Branch :=
  (t.surface.filter fun a ↦ decide (l.tick < a.tick ∧ a.tick < r.tick)).flatMap
    fun a ↦ [⟨l, a⟩, ⟨r, a⟩]

theorem mem_links (t : Tree) (l r : Attack) (e : Branch) :
    e ∈ links t l r ↔ e.child ∈ t.surface ∧ l.tick < e.child.tick ∧
      e.child.tick < r.tick ∧ (e.parent = l ∨ e.parent = r) := by
  cases e
  simp [links]
  grind

def preferred (t : Tree) (l r : Attack) (u v : ℕ) :=
  maxima (links t l r) fun b ↦ u * importance t b.child + v * b.stability

private theorem dominant {a b c d : ℕ} (h : (d+1)*a + b ≤ (d+1)*c + d) : a ≤ c := by
  by_contra! lt
  have bound := Nat.mul_le_mul_left (d+1) (show c+1 ≤ a from lt)
  rw [Nat.mul_succ] at bound
  omega

theorem all_weights (t : Tree) (l r : Attack) (e : Branch) :
    (∀ u v : ℕ, 0 < u → 0 < v → e ∈ preferred t l r u v) ↔
      e ∈ maxima (links t l r) (fun b ↦ importance t b.child) ∧
      e ∈ maxima (links t l r) Branch.stability := by
  simp only [preferred, mem_maxima]
  constructor
  · intro h
    have he := (h 1 1 (by decide) (by decide)).1
    refine ⟨⟨he, fun b hb ↦ ?_⟩, he, fun b hb ↦ ?_⟩
    · have le := (h (e.stability+1) 1 (Nat.succ_pos _) (by decide)).2 b hb
      simp only [one_mul] at le
      exact dominant le
    · have le := (h 1 (importance t e.child+1) (by decide) (Nat.succ_pos _)).2 b hb
      rw [one_mul, one_mul, add_comm (importance t b.child) (_ * b.stability),
        add_comm (importance t e.child) (_ * e.stability)] at le
      exact dominant le
  rintro ⟨⟨he, hi⟩, _, hs⟩ u v _ _
  exact ⟨he, fun b hb ↦ Nat.add_le_add (Nat.mul_le_mul_left u (hi b hb))
    (Nat.mul_le_mul_left v (hs b hb))⟩

open Whitehorne.Figures

theorem competing :
    let a := tonic 0
    let b := tonic 1
    let c := firstInversion 2
    let d := firstInversion 3
    preferred chosen a d 1 2 = [⟨a,b⟩] ∧ preferred chosen a d 2 1 = [⟨a,c⟩] ∧
    preferred chosen a d 1 1 = [⟨a,b⟩,⟨a,c⟩] ∧ links chosen a b = [] := by
  decide +kernel

end Interaction
end Musiclib.Syntax.Analysis.GTTM
