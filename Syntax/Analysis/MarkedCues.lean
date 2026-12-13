import Syntax.Analysis.GroupContext

namespace Musiclib.Syntax.Analysis.GTTM.MarkedCues

structure Labels where
  slur : Attack → Attack → ℕ
  dynamics : Attack → ℕ
  articulation : Attack → ℕ

abbrev GPR2a (s : Labels) (a b c d : Attack) :=
  LocalMaximum silence a b c d ∨ LocalMaximum s.slur a b c d

abbrev GPR3b (s : Labels) := Change s.dynamics
abbrev GPR3c (s : Labels) := Change s.articulation

local instance changeDecidable (f : Attack → ℕ) (a b c d : Attack) :
    Decidable (Change f a b c d) := by
  unfold Change
  infer_instance

def extra (s : Labels) (a b c d : Attack) : ℕ :=
  (if GPR2a s a b c d ∧ ¬ LocalMaximum silence a b c d then 1 else 0) +
  ((if GPR3b s a b c d then 1 else 0) + (if GPR3c s a b c d then 1 else 0))

def count (s : Labels) (a b c d : Attack) := Group.cueCount a b c d + extra s a b c d

theorem count_formula (s : Labels) (a b c d : Attack) : count s a b c d =
    (if GPR2a s a b c d then 1 else 0) +
    (if LocalMaximum onsetDistance a b c d then 1 else 0) +
    (if LocalMaximum registerDistance a b c d then 1 else 0) +
    (if GPR3b s a b c d then 1 else 0) + (if GPR3c s a b c d then 1 else 0) +
    (if a.length = b.length ∧ b.length ≠ c.length ∧ c.length = d.length then 1 else 0) := by
  have proximity : (if LocalMaximum silence a b c d then 1 else 0) +
      (if GPR2a s a b c d ∧ ¬ LocalMaximum silence a b c d then 1 else 0) =
      (if GPR2a s a b c d then 1 else 0 : ℕ) := by
    by_cases hs : LocalMaximum silence a b c d
    · have hit : GPR2a s a b c d := Or.inl hs
      rw [ite_eq_left hs, ite_eq_right (fun h ↦ h.2 hs), ite_eq_left hit]
    · simp [GPR2a, hs]
  rw [count, Group.cueCount, extra, ← proximity]
  ac_rfl

theorem count_le (s : Labels) (a b c d : Attack) : count s a b c d ≤ 6 := by
  have point (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by
    split <;> decide
  rw [count_formula]
  have h₂a := point (GPR2a s a b c d)
  have h₂b := point (LocalMaximum onsetDistance a b c d)
  have h₃a := point (LocalMaximum registerDistance a b c d)
  have h₃b := point (GPR3b s a b c d)
  have h₃c := point (GPR3c s a b c d)
  have h₃d := point (a.length = b.length ∧ b.length ≠ c.length ∧ c.length = d.length)
  have bound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add h₂a h₂b) h₃a) h₃b) h₃c) h₃d
  exact bound

private theorem pos_sum (x y : ℕ) : 0 < x + y ↔ 0 < x ∨ 0 < y := by omega

private theorem pos_point (p : Prop) [Decidable p] : 0 < (if p then 1 else 0 : ℕ) ↔ p := by
  split <;> simp_all

theorem extra_pos (s : Labels) (a b c d : Attack) : 0 < extra s a b c d ↔
    (GPR2a s a b c d ∧ ¬ LocalMaximum silence a b c d) ∨ GPR3b s a b c d ∨ GPR3c s a b c d := by
  simp only [extra, pos_sum, pos_point]

theorem count_pos (s : Labels) (a b c d : Attack) :
    0 < count s a b c d ↔ MarkedBoundary s.slur s.dynamics s.articulation a b c d := by
  rw [count, pos_sum, Group.cueCount_pos, extra_pos]
  constructor
  · rintro (h | ⟨h, hn⟩ | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (h.resolve_left hn))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · by_cases hs : LocalMaximum silence a b c d
      · exact Or.inl (Or.inl hs)
      · exact Or.inr (Or.inl ⟨Or.inr h, hs⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem count_eq_iff (s : Labels) (a b c d : Attack) :
    count s a b c d = Group.cueCount a b c d ↔
      (GPR2a s a b c d → LocalMaximum silence a b c d) ∧
      ¬ GPR3b s a b c d ∧ ¬ GPR3c s a b c d := by
  have eq : count s a b c d = Group.cueCount a b c d ↔ ¬ 0 < extra s a b c d := by
    unfold count
    omega
  rw [eq, extra_pos]
  constructor
  · intro h
    refine ⟨?_, fun hb ↦ h (Or.inr (Or.inl hb)), fun hc ↦ h (Or.inr (Or.inr hc))⟩
    intro hp
    by_contra hn
    exact h (Or.inl ⟨hp, hn⟩)
  · rintro ⟨ha, hb, hc⟩ (⟨hp, hn⟩ | h | h)
    · exact hn (ha hp)
    · exact hb h
    · exact hc h

def unmarked : Labels := ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

theorem unmarked_count (a b c d : Attack) : count unmarked a b c d = Group.cueCount a b c d := by
  rw [count_eq_iff]
  simp [GPR2a, GPR3b, GPR3c, unmarked, LocalMaximum, Change]

def gain (s : Labels) : Group → ℕ
  | .block _ _ => 0
  | .split l r => match l.events.reverse, r.events with
    | b :: a :: _, c :: d :: _ => extra s a b c d
    | _, _ => 0

def prominence (s : Labels) (g : Group) := g.prominence + gain s g

theorem split_count (s : Labels) {l r : Group} {a b c d : Attack} {xs ys : List Attack}
    (hl : l.events.reverse = b :: a :: xs) (hr : r.events = c :: d :: ys) :
    prominence s (.split l r) = count s a b c d := by
  simp only [prominence, Group.prominence, gain, hl, hr, count]

theorem prominence_bounds (s : Labels) (g : Group) :
    g.prominence ≤ prominence s g ∧ prominence s g ≤ g.prominence + 3 := by
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  cases g with
  | block => exact Nat.zero_le _
  | split l r =>
    rw [gain]
    split
    · unfold extra
      split_ifs <;> omega
    · exact Nat.zero_le _

theorem preserves_order (s : Labels) {g h : Group} (lt : g.prominence + 3 < h.prominence) :
    prominence s g < prominence s h :=
  lt_of_le_of_lt (prominence_bounds s g).2 (lt_of_lt_of_le lt (prominence_bounds s h).1)

def salient (s : Labels) : Group → Bool
  | .block _ _ => true
  | .split l r => (decide (max (prominence s l) (prominence s r) ≤ prominence s (.split l r)) &&
      salient s l) && salient s r

def scores (s : Labels) : Group → List ℕ
  | .block _ _ => []
  | .split l r => prominence s (.split l r) :: (scores s l ++ scores s r)

theorem salient_descendant (s : Labels) (g : Group) (h : salient s g = true)
    {n : ℕ} (hn : n ∈ scores s g) : n ≤ prominence s g := by
  induction g with
  | block => cases hn
  | split l r hl hr =>
    simp only [salient, Bool.and_eq_true, decide_eq_true_eq, max_le_iff] at h
    rw [scores, List.mem_cons, List.mem_append] at hn
    rcases hn with rfl | hn | hn
    · exact le_rfl
    · exact (hl h.1.2 hn).trans h.1.1.1
    · exact (hr h.2 hn).trans h.1.1.2

theorem prominence_eq (s : Labels) (h : ∀ a b c d, count s a b c d = Group.cueCount a b c d)
    (g : Group) : prominence s g = g.prominence := by
  have zero (a b c d : Attack) : extra s a b c d = 0 := by
    have eq := h a b c d
    unfold count at eq
    omega
  cases g with
  | block => rfl
  | split l r =>
    unfold prominence
    rw [gain]
    split
    · rw [zero, Nat.add_zero]
    · rfl

theorem salient_eq (s : Labels) (h : ∀ a b c d, count s a b c d = Group.cueCount a b c d)
    (g : Group) : salient s g = g.salient := by
  induction g with
  | block => rfl
  | split l r hl hr => simp only [salient, Group.salient, hl, hr, prominence_eq s h]

theorem unmarked_salient (g : Group) : salient unmarked g = g.salient :=
  salient_eq unmarked unmarked_count g

abbrev MPR5fDuration (m : Meter) (xs : List Attack) (reducedHarmony : GroupContext.Marks) :=
  GroupContext.Marked m xs reducedHarmony

theorem duration_iff (m : Meter) (xs : List Attack) (h : GroupContext.Marks) :
    MPR5fDuration m xs h ↔ ∀ a ∈ xs, ∀ b ∈ xs, ∀ u v : ℕ, h a = some u → h b = some v →
      u < v → m.strength a.tick < m.strength b.tick :=
  GroupContext.marked_iff m xs h

theorem duration_pair (m : Meter) {a b : Attack} {h : GroupContext.Marks} {u v : ℕ}
    (ha : h a = some u) (hb : h b = some v) :
    MPR5fDuration m [a,b] h ↔ (u < v → m.strength a.tick < m.strength b.tick) ∧
      (v < u → m.strength b.tick < m.strength a.tick) := by
  rw [duration_iff]
  constructor
  · intro cmp
    exact ⟨cmp a (by simp) b (by simp) u v ha hb, cmp b (by simp) a (by simp) v u hb ha⟩
  · rintro ⟨ab, ba⟩ x hx y hy i j hi hj lt
    rw [List.mem_cons, List.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ((ne_of_lt lt) (Option.some.inj (hi.symm.trans hj))).elim
    · rw [Option.some.inj (hi.symm.trans ha), Option.some.inj (hj.symm.trans hb)] at lt
      exact ab lt
    · rw [Option.some.inj (hi.symm.trans hb), Option.some.inj (hj.symm.trans ha)] at lt
      exact ba lt
    · exact ((ne_of_lt lt) (Option.some.inj (hi.symm.trans hj))).elim

theorem root_pair (m : Meter) (a b : Attack) :
    MPR5f m [a,b] ↔ (a.root ≠ b.root → m.stride ∣ b.tick) := by
  constructor
  · intro h
    exact h [] a b [] rfl
  · intro h pre x y post eq
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      rcases eq with ⟨rfl, rfl, _⟩
      exact h
    | cons z zs =>
      have len := congrArg List.length eq
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      omega

namespace Examples
open Whitehorne.Figures

def cues (i j k : ℕ) : Labels where
  slur := fun _ b ↦ if b.tick = i then 1 else 0
  dynamics := fun a ↦ if a.tick < j then 0 else 1
  articulation := fun a ↦ if a.tick < k then 0 else 1

theorem separate :
    let a := tonic 0
    let b := tonic 1
    let c := tonic 2
    let d := tonic 3
    Group.cueCount a b c d = 0 ∧ count (cues 2 0 0) a b c d = 1 ∧
    count (cues 0 2 0) a b c d = 1 ∧ count (cues 0 0 2) a b c d = 1 ∧
    count (cues 2 2 2) a b c d = 3 ∧ count (cues 1 1 1) a b c d = 0 := by
  decide +kernel

theorem shared_proximity :
    let a := tonic 0
    let b := tonic 1
    let c := tonic 3
    let d := tonic 4
    Group.cueCount a b c d = 2 ∧ count (cues 3 0 0) a b c d = 2 ∧
    count (cues 3 3 3) a b c d = 4 := by
  decide +kernel

theorem full_count :
    let c := { firstInversion 4 with length := 2 }
    let d := { firstInversion 6 with length := 2 }
    Group.cueCount (tonic 0) (tonic 1) c d = 4 ∧
    count (cues 4 4 4) (tonic 0) (tonic 1) c d = 6 := by
  decide +kernel

def nested (note : ℕ → Attack) :=
  Group.split (.split (.block (tonic 0) [tonic 1]) (.block (note 2) [note 3]))
    (.block (note 4) [note 5])

theorem salience_change :
    let g := nested tonic
    let h := nested firstInversion
    g.scores = [0,0] ∧ g.salient = true ∧ scores (cues 4 2 2) g = [1,2] ∧
    salient (cues 4 2 2) g = false ∧ h.scores = [0,1] ∧ h.salient = false ∧
    scores (cues 4 4 4) h = [3,1] ∧ salient (cues 4 4 4) h = true := by
  decide +kernel

open Musiclib.Syntax.Analysis.GTTM.Example

def arrival : Attack := { closing with tick := 8 }

def harmony : GroupContext.Marks := fun a ↦ if a.tick = 3 then some 5 else some 2

theorem root_only :
    MPR5f commonTime [dominant,arrival] ∧ ¬ MPR5fDuration commonTime [dominant,arrival] harmony := by
  rw [root_pair]
  decide +kernel

theorem duration_only :
    MPR5fDuration (.triple .pulse) [dominant,arrival] harmony ∧
    ¬ MPR5f (.triple .pulse) [dominant,arrival] := by
  rw [root_pair]
  decide +kernel

end Examples
end Musiclib.Syntax.Analysis.GTTM.MarkedCues
