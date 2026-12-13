import Syntax.Analysis.RuleCriteria

namespace Musiclib.Syntax.Analysis.GTTM.GroupContext

structure Candidate (m : Meter) (xs : List Attack) where
  grouping : Group
  time : Tree
  prolong : Tree
  surface : grouping.events = xs
  timed : TimeSpan m grouping time
  projected : Prolongation grouping prolong

variable {m : Meter} {xs : List Attack}

def Candidate.timeLoss (r : Candidate m xs) := conflicts m r.time

def Candidate.prolongLoss (r : Candidate m xs) :=
  weight (fun _ ↦ true) r.prolong -
    weight (fun e ↦ decide (importance r.time e.child ≤ importance r.time e.parent)) r.prolong

theorem time_zero (r : Candidate m xs) : r.timeLoss = 0 ↔ PrefersMeter m r.time :=
  conflict_free m r.time

theorem prolong_zero (r : Candidate m xs) : r.prolongLoss = 0 ↔ PrefersSpan r.time r.prolong := by
  let ok := fun e : Branch ↦ decide (importance r.time e.child ≤ importance r.time e.parent)
  have h := full_weight ok r.prolong
  rw [Candidate.prolongLoss, Nat.sub_eq_zero_iff_le]
  constructor
  · intro le
    simpa only [PrefersSpan, ok, decide_eq_true_eq] using h.2.mp (le_antisymm h.1 le)
  · intro hp
    apply le_of_eq
    symm
    apply h.2.mpr
    intro e he
    simpa only [ok, decide_eq_true_eq] using hp e he

abbrev Joint (r : Candidate m xs) := PrefersMeter m r.time ∧ PrefersSpan r.time r.prolong

theorem joint_iff (r : Candidate m xs) : Joint r ↔ r.timeLoss = 0 ∧ r.prolongLoss = 0 := by
  rw [time_zero, prolong_zero]

theorem joint_group {r : Candidate m xs} (h : Joint r) {ys : List Attack}
    (hy : ys ∈ r.grouping.parts) :
    ∃ sub ∈ spans r.time, sub.surface = ys ∧ importance r.time sub.head ≤ importance r.time r.prolong.head ∧
      ∀ a ∈ ys, m.strength a.tick ≤ m.strength sub.head.tick :=
  group_preferences r.timed r.projected h.1 h.2 hy

abbrev GPR7 (r s : Candidate m xs) :=
  r.timeLoss < s.timeLoss ∨ r.prolongLoss < s.prolongLoss

theorem conflict_iff (r s : Candidate m xs) : GPR7 r s ∧ GPR7 s r ↔
    (r.timeLoss < s.timeLoss ∧ s.prolongLoss < r.prolongLoss) ∨
    (s.timeLoss < r.timeLoss ∧ r.prolongLoss < s.prolongLoss) := by
  constructor
  · rintro ⟨a | a, b | b⟩
    · exact (a.not_ge b.le).elim
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨b, a⟩
    · exact (a.not_ge b.le).elim
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨Or.inl a, Or.inr b⟩
    · exact ⟨Or.inr b, Or.inl a⟩

theorem tie_iff (r s : Candidate m xs) : ¬ GPR7 r s ∧ ¬ GPR7 s r ↔
    r.timeLoss = s.timeLoss ∧ r.prolongLoss = s.prolongLoss := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨le_antisymm (le_of_not_gt fun h ↦ b (Or.inl h)) (le_of_not_gt fun h ↦ a (Or.inl h)),
      le_antisymm (le_of_not_gt fun h ↦ b (Or.inr h)) (le_of_not_gt fun h ↦ a (Or.inr h))⟩
  · rintro ⟨ht, hp⟩
    simp [GPR7, ht, hp]

def preferred (rs : List (Candidate m xs)) :=
  rs.filter fun r ↦ decide ((∀ s ∈ rs, r.timeLoss ≤ s.timeLoss) ∨
    (∀ s ∈ rs, r.prolongLoss ≤ s.prolongLoss))

theorem mem_preferred (rs : List (Candidate m xs)) (r : Candidate m xs) :
    r ∈ preferred rs ↔ r ∈ rs ∧ ((∀ s ∈ rs, r.timeLoss ≤ s.timeLoss) ∨
      (∀ s ∈ rs, r.prolongLoss ≤ s.prolongLoss)) := by
  simp only [preferred, List.mem_filter, decide_eq_true_eq]

theorem grouping_iff (rs : List (Candidate m xs)) (g : Group) :
    g ∈ (preferred rs).map Candidate.grouping ↔
      ∃ r ∈ rs, r.grouping = g ∧ ((∀ s ∈ rs, r.timeLoss ≤ s.timeLoss) ∨
        (∀ s ∈ rs, r.prolongLoss ≤ s.prolongLoss)) := by
  simp only [List.mem_map, mem_preferred]
  exact ⟨fun ⟨r, ⟨hr, best⟩, eq⟩ ↦ ⟨r, hr, eq, best⟩,
    fun ⟨r, hr, eq, best⟩ ↦ ⟨r, ⟨hr, best⟩, eq⟩⟩

theorem preferred_nonempty (rs : List (Candidate m xs)) : preferred rs ≠ [] ↔ rs ≠ [] := by
  classical
  constructor
  · rintro h rfl
    exact h rfl
  intro h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rs h
  obtain ⟨y, hy, best⟩ := rs.toFinset.exists_min_image (fun r ↦ r.timeLoss)
    ⟨x, List.mem_toFinset.mpr hx⟩
  apply List.ne_nil_of_mem (a := y)
  exact (mem_preferred rs y).mpr ⟨List.mem_toFinset.mp hy,
    Or.inl fun s hs ↦ best s (List.mem_toFinset.mpr hs)⟩

theorem preferred_iff {rs : List (Candidate m xs)} {w : Candidate m xs} (hw : w ∈ rs)
    (h : Joint w) (r : Candidate m xs) :
    r ∈ preferred rs ↔ r ∈ rs ∧ (PrefersMeter m r.time ∨ PrefersSpan r.time r.prolong) := by
  obtain ⟨ht, hp⟩ := (joint_iff w).mp h
  rw [mem_preferred, ← time_zero r, ← prolong_zero r]
  constructor
  · rintro ⟨hr, best | best⟩
    · exact ⟨hr, Or.inl (Nat.eq_zero_of_le_zero ((best w hw).trans ht.le))⟩
    · exact ⟨hr, Or.inr (Nat.eq_zero_of_le_zero ((best w hw).trans hp.le))⟩
  · rintro ⟨hr, eq | eq⟩
    · exact ⟨hr, Or.inl fun _ _ ↦ eq.le.trans (Nat.zero_le _)⟩
    · exact ⟨hr, Or.inr fun _ _ ↦ eq.le.trans (Nat.zero_le _)⟩

theorem unbeaten_iff {rs : List (Candidate m xs)} {w : Candidate m xs} (hw : w ∈ rs)
    (h : Joint w) (r : Candidate m xs) : (∀ s ∈ rs, ¬ GPR7 s r) ↔ Joint r := by
  obtain ⟨ht, hp⟩ := (joint_iff w).mp h
  rw [joint_iff r]
  constructor
  · intro all
    have bound := all w hw
    exact ⟨le_antisymm ((le_of_not_gt fun lt ↦ bound (Or.inl lt)).trans ht.le) (Nat.zero_le _),
      le_antisymm ((le_of_not_gt fun lt ↦ bound (Or.inr lt)).trans hp.le) (Nat.zero_le _)⟩
  · rintro ⟨a, b⟩ s _
    simp [GPR7, a, b]

namespace ExamplePair
open Musiclib.Syntax.Analysis.GTTM.Example

def reading (divided : Bool) (t p : HeadSide) : Candidate commonTime [dominant, closing] where
  grouping := if divided then .split (.block dominant []) (.block closing [])
    else .block dominant [closing]
  time := .join t (.event dominant) (.event closing)
  prolong := .join p (.event dominant) (.event closing)
  surface := by cases divided <;> rfl
  timed := by cases divided <;> cases t <;> decide +kernel
  projected := by cases divided <;> cases p <;> decide +kernel

theorem opposite :
    let a := reading false .right .left
    let b := reading true .left .left
    a.grouping.parts ≠ b.grouping.parts ∧
    (a.timeLoss, a.prolongLoss) = (0, 4) ∧ (b.timeLoss, b.prolongLoss) = (4, 0) ∧
    GPR7 a b ∧ GPR7 b a ∧ ¬ Joint a ∧ ¬ Joint b := by
  decide +kernel

theorem strict_extension :
    let a := reading false .right .left
    let b := reading true .left .left
    let c := reading true .right .right
    let d := reading false .left .right
    Joint c ∧ GPR7 c d ∧ ¬ GPR7 d c ∧
    (preferred [a,b,c,d]).map (fun r ↦ (r.timeLoss, r.prolongLoss)) = [(0,4),(4,0),(0,0)] := by
  decide +kernel

end ExamplePair

abbrev Marks := Attack → Option ℕ

structure Durations where
  dynamics : Marks
  slur : Marks
  articulation : Marks
  reducedPitch : Marks

def inceptions (xs : List Attack) (d : Marks) := xs.filter fun a ↦ (d a).isSome

abbrev Marked (m : Meter) (xs : List Attack) (d : Marks) :=
  MPR5 m (inceptions xs d) (fun a ↦ (d a).getD 0)

abbrev MPR5b (m : Meter) (xs : List Attack) (d : Durations) := Marked m xs d.dynamics
abbrev MPR5c (m : Meter) (xs : List Attack) (d : Durations) := Marked m xs d.slur
abbrev MPR5d (m : Meter) (xs : List Attack) (d : Durations) := Marked m xs d.articulation
abbrev MPR5e (m : Meter) (xs : List Attack) (d : Durations) := Marked m xs d.reducedPitch

theorem marked_iff (m : Meter) (xs : List Attack) (d : Marks) :
    Marked m xs d ↔ ∀ a ∈ xs, ∀ b ∈ xs, ∀ u v : ℕ, d a = some u → d b = some v →
      u < v → m.strength a.tick < m.strength b.tick := by
  simp only [Marked, MPR5, inceptions, List.mem_filter]
  constructor
  · intro h a ha b hb u v hu hv lt
    apply h a ⟨ha, by simp [hu]⟩ b ⟨hb, by simp [hv]⟩
    simpa [hu, hv] using lt
  · rintro h a ⟨ha, ma⟩ b ⟨hb, mb⟩ lt
    cases hu : d a with
    | none => simp [hu] at ma
    | some u =>
      cases hv : d b with
      | none => simp [hv] at mb
      | some v => exact h a ha b hb u v hu hv (by simpa [hu, hv] using lt)

theorem complete_marks (m : Meter) (xs : List Attack) (d : Attack → ℕ) :
    Marked m xs (fun a ↦ some (d a)) ↔ MPR5 m xs d := by
  rw [marked_iff]
  constructor
  · intro h a ha b hb
    exact h a ha b hb (d a) (d b) rfl rfl
  · intro h a ha b hb u v hu hv
    cases Option.some.inj hu
    cases Option.some.inj hv
    exact h a ha b hb

theorem marked_longest {t : Tree} {d : Marks} (hm : PrefersMeter m t)
    (hd : Marked m t.surface d) {a : Attack} (ha : a ∈ t.surface)
    {u v : ℕ} (hu : d a = some u) (hv : d t.head = some v) : u ≤ v := by
  apply le_of_not_gt
  intro lt
  exact (hm t (whole_span t) a ha).not_gt
    ((marked_iff _ _ _).mp hd t.head t.head_mem_surface a ha v u hv hu lt)

theorem incompatible {d e : Marks} {a b : Attack} (ha : a ∈ xs) (hb : b ∈ xs)
    {u v w z : ℕ} (du : d a = some u) (dv : d b = some v)
    (ew : e a = some w) (ez : e b = some z) (lt : u < v) (gt : z < w) (m : Meter) :
    ¬ (Marked m xs d ∧ Marked m xs e) := by
  rintro ⟨hd, he⟩
  exact ((marked_iff _ _ _).mp hd a ha b hb u v du dv lt).not_ge
    ((marked_iff _ _ _).mp he b hb a ha z w ez ew gt).le

namespace ExampleMarks
open Musiclib.Syntax.Analysis.GTTM.Example

def notes : List Attack := [dominant, { closing with tick := 8 }]

def marks : Durations where
  dynamics := fun a ↦ if a.tick = 3 then some 1 else some 4
  slur := fun a ↦ if a.tick = 3 then some 3 else some 1
  articulation := fun _ ↦ some 2
  reducedPitch := fun a ↦ if a.tick = 3 then some 3 else none

theorem separate :
    let three := Meter.triple .pulse
    MPR5b commonTime notes marks ∧ ¬ MPR5c commonTime notes marks ∧
    ¬ MPR5b three notes marks ∧ MPR5c three notes marks ∧
    MPR5d commonTime notes marks ∧ MPR5d three notes marks ∧
    MPR5e commonTime notes marks ∧ MPR5e three notes marks ∧
    inceptions notes marks.reducedPitch = [dominant] ∧
    ¬ MPR5 commonTime notes (fun a ↦ (marks.reducedPitch a).getD 0) := by
  decide +kernel

theorem distinguish :
    let changed := { marks with articulation := marks.slur, reducedPitch := marks.dynamics }
    ¬ MPR5d commonTime notes changed ∧ MPR5e commonTime notes changed ∧
    MPR5d (.triple .pulse) notes changed ∧ ¬ MPR5e (.triple .pulse) notes changed := by
  decide +kernel

end ExampleMarks

end Musiclib.Syntax.Analysis.GTTM.GroupContext
