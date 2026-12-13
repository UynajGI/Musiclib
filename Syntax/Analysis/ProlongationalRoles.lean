import Syntax.Analysis.RuleCriteria
import Mathlib.Data.Finset.Card

namespace Musiclib.Syntax.Analysis.GTTM.Roles
open Musiclib.Core

private def expand (es : List Branch) (seen : Finset Attack) :=
  seen ∪ ((es.filter fun e ↦ decide (e.parent ∈ seen)).map Branch.child).toFinset

private theorem mem_expand (es : List Branch) (s : Finset Attack) (a : Attack) :
    a ∈ expand es s ↔ a ∈ s ∨ ∃ e ∈ es, e.parent ∈ s ∧ e.child = a := by
  simp [expand, and_assoc]

private theorem grows (es : List Branch) (s : Finset Attack) : s ⊆ expand es s :=
  fun a h ↦ (mem_expand es s a).mpr (.inl h)

private def search (es : List Branch) (s : Finset Attack) : ℕ → Finset Attack
  | 0 => s
  | n + 1 => if expand es s = s then s else search es (expand es s) n

private theorem closed (es : List Branch) (u : Finset Attack)
    (hu : ∀ e ∈ es, e.child ∈ u) (s : Finset Attack) (n : ℕ)
    (hs : s ⊆ u) (hn : u.card ≤ s.card + n) :
    s ⊆ search es s n ∧ expand es (search es s n) = search es s n := by
  induction n generalizing s with
  | _ =>
    have sub : expand es s ⊆ u := by
      intro a ha
      rcases (mem_expand es s a).mp ha with h | ⟨e, he, _, rfl⟩
      · exact hs h
      · exact hu e he
    have grow := grows es s
    by_cases eq : expand es s = s
    · simp [search, eq]
    have lt := Finset.card_lt_card (show s ⊂ expand es s from ⟨grow,
      fun h ↦ eq (Finset.Subset.antisymm h grow)⟩)
    first
    | exact False.elim (by have := Finset.card_le_card sub; omega)
    | rename_i n ih
      simp only [search, eq, ↓reduceIte]
      obtain ⟨incl, h⟩ := ih _ sub (by omega)
      exact ⟨Finset.Subset.trans grow incl, h⟩

private theorem transitive {es : List Branch} {a b c : Attack} (h : Depends es a b)
    (k : Depends es b c) : Depends es a c := by
  induction h with
  | root => exact k
  | step he _ ih => exact .step he (ih k)

private theorem sound (es : List Branch) (a : Attack) (s : Finset Attack) (n : ℕ)
    (h : ∀ b ∈ s, Depends es a b) : ∀ b ∈ search es s n, Depends es a b := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [search]
    split
    · exact h
    apply ih
    intro b hb
    rcases (mem_expand es s b).mp hb with hb | ⟨e, he, hp, rfl⟩
    · exact h b hb
    · exact transitive (h _ hp) (.step he (.root _))

def reachable (es : List Branch) (a : Attack) :=
  search es {a} (insert a (es.map Branch.child).toFinset).card

theorem mem_reachable (es : List Branch) (a b : Attack) :
    b ∈ reachable es a ↔ Depends es a b := by
  constructor
  · exact sound es a {a} _ (by simp [Depends.root]) b
  let u := insert a (es.map Branch.child).toFinset
  have hu : ∀ e ∈ es, e.child ∈ u := fun e he ↦
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem he))
  obtain ⟨seed, fix⟩ := closed es u hu {a} u.card (by simp [u]) (by omega)
  change ({a} : Finset Attack) ⊆ reachable es a at seed
  change expand es (reachable es a) = reachable es a at fix
  suffices ∀ x y, Depends es x y → x ∈ reachable es a → y ∈ reachable es a from
    fun h ↦ this _ _ h (seed (by simp))
  intro x y h
  induction h with
  | root => exact id
  | step he _ ih =>
    intro hx
    apply ih
    rw [← fix]
    exact (mem_expand _ _ _).mpr (.inr ⟨_, he, hx, rfl⟩)

structure Cadence where
  before : List Attack
  first : Attack
  rest : List Attack
  pattern : List Attack → Prop
  closes : List Attack → List Attack → Prop
  hasBeginning : before ≠ []
  hasEnding : rest ≠ []
  progression : pattern (first :: rest)
  ending : closes (before ++ first :: rest) (first :: rest)

def Cadence.surface (g : Cadence) := g.before ++ g.first :: g.rest

theorem Cadence.cadenced (g : Cadence) : CadencedGroup g.pattern g.closes g.surface := by
  refine ⟨g.before, g.first :: g.rest, g.hasBeginning, rfl, ?_, g.progression, g.ending⟩
  have pos := List.length_pos_of_ne_nil g.hasEnding
  simp only [List.length_cons]
  omega

structure Reading (g : Cadence) where
  tree : Tree
  same : tree.surface = g.surface
  ordered : Ordered tree

theorem Reading.prolongation {g : Cadence} (r : Reading g) (group : Group)
    (h : group.events = g.surface) :
    Prolongation group r.tree :=
  ⟨r.same.trans h.symm, projective_of_ordered _ r.ordered⟩

structure Criteria where
  beginning : Tree → Attack → Bool
  ending : Tree → Attack → Bool
  clauseC : Tree → Branch → Bool
  subdominant : Tree → Branch → Bool
  rank : Tree → Attack → ℕ

inductive Form where
  | four | five | either
  deriving DecidableEq

variable {g : Cadence}

abbrev Top (rank : Attack → ℕ) (es : List Branch) (a x : Attack) :=
  ∀ e ∈ es, e.parent = a → rank e.child ≤ rank x

abbrev Next (rank : Attack → ℕ) (es : List Branch) (a x y : Attack) :=
  rank y < rank x ∧ ∀ e ∈ es, e.parent = a → rank e.child < rank x → rank e.child ≤ rank y

abbrev Right (es : List Branch) (a x : Attack) :=
  (⟨a, x⟩ : Branch) ∈ es ∧ a.tick < x.tick

abbrev Four (k : Criteria) (t : Tree) (a : Attack) :=
  ∃ d ∈ t.surface, Right (branches t) a d ∧ connection a d = .progression ∧
    Top (k.rank t) (branches t) a d

abbrev Five (k : Criteria) (t : Tree) (a : Attack) :=
  ∃ c ∈ t.surface, Right (branches t) a c ∧ k.clauseC t ⟨a, c⟩ = true ∧
    Top (k.rank t) (branches t) a c ∧ ∃ d ∈ t.surface, Right (branches t) a d ∧
      connection a d = .progression ∧ Next (k.rank t) (branches t) a c d

abbrev Opening (k : Criteria) (f : Form) (t : Tree) :=
  ∃ a ∈ t.surface, k.beginning t a = true ∧
    ((f ≠ .five ∧ Four k t a) ∨ (f ≠ .four ∧ Five k t a))

abbrev Ending (k : Criteria) (r : Reading g) :=
  ∃ b ∈ g.first :: g.rest, k.ending r.tree b = true

abbrev Left (k : Criteria) (t : Tree) (p e : Attack) :=
  e.tick < p.tick ∧ connection p e = .progression ∧ k.subdominant t ⟨p, e⟩ = true

abbrev Elaboration (k : Criteria) (t : Tree) (p e : Attack) :=
  Left k t p e ∧ Depends (branches t) p e ∧
    ∀ x ∈ t.surface, x ≠ p → Depends (branches t) p x → k.rank t x ≤ k.rank t e

def Realizes (k : Criteria) (f : Form) (r : Reading g) :=
  Opening k f r.tree ∧ Ending k r ∧ ∃ e ∈ r.tree.surface, Elaboration k r.tree g.first e

def check (k : Criteria) (f : Form) (r : Reading g) : Bool :=
  let t := r.tree
  let descendants := reachable (branches t) g.first
  decide (Opening k f t ∧ Ending k r ∧ ∃ e ∈ t.surface, Left k t g.first e ∧
    e ∈ descendants ∧ ∀ x ∈ t.surface, x ≠ g.first → x ∈ descendants → k.rank t x ≤ k.rank t e)

theorem check_iff (k : Criteria) (f : Form) (r : Reading g) :
    check k f r = true ↔ Realizes k f r := by
  simp only [check, decide_eq_true_eq, mem_reachable, Realizes, Elaboration]

theorem either_iff (k : Criteria) (r : Reading g) :
    Realizes k .either r ↔ Realizes k .four r ∨ Realizes k .five r := by
  simp only [Realizes, Opening, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false,
    true_and, false_and, or_false, false_or]
  constructor
  · rintro ⟨⟨a, ha, h, hf | hf⟩, b, e⟩
    · exact .inl ⟨⟨a, ha, h, hf⟩, b, e⟩
    · exact .inr ⟨⟨a, ha, h, hf⟩, b, e⟩
  · rintro (⟨⟨a, ha, h, hf⟩, b, e⟩ | ⟨⟨a, ha, h, hf⟩, b, e⟩)
    · exact ⟨⟨a, ha, h, .inl hf⟩, b, e⟩
    · exact ⟨⟨a, ha, h, .inr hf⟩, b, e⟩

def PRPR6 (k : Criteria) (f : Form) (rs : List (Reading g)) :=
  let ok := rs.filter (check k f)
  if ok.isEmpty then rs else ok

theorem preferred_iff (k : Criteria) (f : Form) (rs : List (Reading g)) (r : Reading g) :
    r ∈ PRPR6 k f rs ↔ r ∈ rs ∧ ∀ s ∈ rs, Realizes k f s → Realizes k f r := by
  unfold PRPR6
  dsimp only
  split
  · rename_i h
    have empty := List.isEmpty_iff.mp h
    refine ⟨fun hr ↦ ⟨hr, ?_⟩, And.left⟩
    intro s hs ok
    have hit := List.mem_filter.mpr ⟨hs, (check_iff k f s).mpr ok⟩
    rw [empty] at hit
    contradiction
  · rename_i h
    rw [List.mem_filter, check_iff]
    refine ⟨fun a ↦ ⟨a.1, fun _ _ _ ↦ a.2⟩, ?_⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ (fun eq ↦ h (List.isEmpty_iff.mpr eq))
    rw [List.mem_filter, check_iff] at hs
    exact fun a ↦ ⟨a.1, a.2 s hs.1 hs.2⟩

theorem nonempty_iff (k : Criteria) (f : Form) (rs : List (Reading g)) :
    PRPR6 k f rs ≠ [] ↔ rs ≠ [] := by
  unfold PRPR6
  dsimp only
  split
  · rfl
  · rename_i h
    exact iff_of_true (fun eq ↦ h (List.isEmpty_iff.mpr eq)) (by rintro rfl; simp at h)

theorem tie {k : Criteria} {f : Form} {rs : List (Reading g)} {r s : Reading g}
    (hr : r ∈ rs) (hs : s ∈ rs) (h : Realizes k f r ↔ Realizes k f s) :
    r ∈ PRPR6 k f rs ↔ s ∈ PRPR6 k f rs := by
  simp only [preferred_iff, hr, hs, h, true_and]

theorem next_iff (rank : Attack → ℕ) (es : List Branch) (a c d : Attack) :
    Next rank es a c d ↔ rank d < rank c ∧
      ¬ ∃ e ∈ es, e.parent = a ∧ rank d < rank e.child ∧ rank e.child < rank c := by
  constructor
  · rintro ⟨h, top⟩
    refine ⟨h, ?_⟩
    rintro ⟨e, he, ha, hd, hc⟩
    exact hd.not_ge (top e he ha hc)
  · rintro ⟨h, gap⟩
    exact ⟨h, fun e he ha hc ↦ le_of_not_gt fun hd ↦ gap ⟨e, he, ha, hd, hc⟩⟩

private theorem decreases {t : Tree} {rank : Attack → ℕ}
    (strict : ∀ b ∈ branches t, rank b.child < rank b.parent) {p e : Attack}
    (dep : Depends (branches t) p e) : p = e ∨ rank e < rank p := by
  induction dep with
  | root => exact .inl rfl
  | step h _ ih =>
    have lt := strict _ h
    rcases ih with rfl | ih
    · exact .inr lt
    · exact .inr (ih.trans lt)

theorem direct_of_strict {k : Criteria} {t : Tree} {p e : Attack}
    (strict : ∀ b ∈ branches t, k.rank t b.child < k.rank t b.parent)
    (h : Elaboration k t p e) : (⟨p, e⟩ : Branch) ∈ branches t := by
  obtain ⟨⟨earlier, _⟩, dep, top⟩ := h
  cases dep with
  | root => exact False.elim ((lt_irrefl _) earlier)
  | @step _ b _ edge tail =>
    rcases decreases strict tail with rfl | drop
    · exact edge
    have mem : b ∈ t.surface := (head_and_children t).mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_map_of_mem edge))
    have ne : b ≠ p := fun eq ↦ (strict _ edge).ne (congrArg (k.rank t) eq)
    exact False.elim (drop.not_ge (top b mem ne (.step edge (.root _))))

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example

def submediant : Attack := ⟨2, 1, ⟨.A, 0, 3⟩, ⟨.C, 0, 5⟩, 9⟩
def fourth : Attack := ⟨3, 1, ⟨.F, 0, 3⟩, ⟨.A, 0, 4⟩, 5⟩
def second : Attack := ⟨4, 1, ⟨.D, 0, 3⟩, ⟨.F, 0, 4⟩, 2⟩
def penult := {dominant with tick := 5}
def finalChord := {closing with tick := 6}

def passage : Cadence where
  before := [opening, inversion, submediant, fourth, second]
  first := penult
  rest := [finalChord]
  pattern xs := xs.map Attack.root = [7, 0]
  closes xs ys := xs.getLast? = ys.getLast? ∧ ys.getLast? = some finalChord
  hasBeginning := by decide
  hasEnding := by decide
  progression := by decide +kernel
  ending := by decide +kernel

def cadenceTree : Tree :=
  .join .right (.join .right (.join .right (.event fourth) (.event second)) (.event penult))
    (.event finalChord)

def short : Reading passage where
  tree := .join .right
    (.join .left (.event opening) (.join .right (.event inversion) (.event submediant)))
    cadenceTree
  same := rfl
  ordered := by decide +kernel

def long : Reading passage where
  tree := .join .right
    (.join .left (.join .left (.event opening) (.event inversion)) (.event submediant))
    cadenceTree
  same := rfl
  ordered := by decide +kernel

def criteria : Criteria where
  beginning _ a := decide (a.tick = 0)
  ending _ b := decide (b.tick = 6)
  clauseC _ e := decide (connection e.parent e.child = .weak)
  subdominant _ e := decide (e.child.root = 5)
  rank _ x := if x.tick = 2 then 1 else 2

set_option maxHeartbeats 800000 in
theorem alternatives :
    Realizes criteria .four short ∧ ¬ Realizes criteria .five short ∧
    Realizes criteria .five long ∧ ¬ Realizes criteria .four long := by
  simp only [← check_iff]
  decide +kernel

theorem comparison :
    PRPR6 criteria .four [short, long] = [short] ∧
    PRPR6 criteria .five [short, long] = [long] ∧
    PRPR6 criteria .either [short, long] = [short, long] ∧
    PRPR6 criteria .four [long] = [long] := by
  obtain ⟨a, b, c, d⟩ := alternatives
  have x := (either_iff criteria short).mpr (.inl a)
  have y := (either_iff criteria long).mpr (.inr c)
  simp [PRPR6, check_iff, a, b, c, d, x, y]

theorem indirect :
    Elaboration criteria long.tree penult fourth ∧
    ¬ ∃ e ∈ long.tree.surface, Left criteria long.tree penult e ∧
      (⟨penult, e⟩ : Branch) ∈ branches long.tree := by
  simp only [Elaboration, ← mem_reachable]
  decide +kernel

theorem strong_only :
    let strong := {criteria with
      clauseC := fun _ e ↦ decide (connection e.parent e.child = .strong)}
    Realizes criteria .five long ∧ ¬ Realizes strong .either long := by
  dsimp only
  refine ⟨alternatives.2.2.1, ?_⟩
  simp only [← check_iff]
  decide +kernel

theorem tied_ranks :
    let tied := {criteria with rank := fun _ _ ↦ 1}
    Realizes tied .four long ∧ ¬ Realizes tied .five long := by
  dsimp only
  simp only [← check_iff]
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM.Roles
