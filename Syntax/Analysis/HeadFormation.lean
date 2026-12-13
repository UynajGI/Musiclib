import Syntax.Analysis.CadentialRetention

namespace Musiclib.Syntax.Analysis.GTTM.HeadFormation
open Musiclib.Core

inductive Kind where
  | regular | augmented
  deriving DecidableEq

inductive Head where
  | single (a : Attack)
  | pair (p : Retention.Pair)
  deriving DecidableEq

def Head.events : Head → List Attack
  | .single a => [a]
  | .pair p => [p.first, p.last]

structure Child where
  kind : Kind
  head : Head
  deriving DecidableEq

structure Source where
  index : ℕ
  child : Child
  deriving DecidableEq

abbrev Based (xs : List Child) (ss : List Source) :=
  ss.Pairwise (fun a b ↦ a.index < b.index) ∧ ∀ s ∈ ss, xs[s.index]? = some s.child

theorem source_at {xs : List Child} {ss : List Source} (h : Based xs ss) {s : Source}
    (hs : s ∈ ss) : ∃ i : Fin xs.length, i.val = s.index ∧ xs[i] = s.child := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (h.2 s hs)
  exact ⟨⟨s.index, lt⟩, rfl, eq⟩

theorem unique_at {xs : List Child} {ss tt : List Source} (h : Based xs ss) (k : Based xs tt)
    {s t : Source} (hs : s ∈ ss) (ht : t ∈ tt) (eq : s.index = t.index) : s = t := by
  have look := h.2 s hs
  rw [eq, k.2 t ht] at look
  cases s
  cases t
  simp_all only [Option.some.injEq]

structure Policy (Op : Type) where
  fuse : List Child → List Source → Attack → Bool
  act : List Child → Op → List Source → Attack → Bool
  keep : List Child → Source → Source → Retention.Pair → Bool

inductive Witness (Op : Type) where
  | ordinary (s : Source)
  | fusion (ss : List Source) (a : Attack)
  | transformation (op : Op) (ss : List Source) (a : Attack)
  | retention (s t : Source) (p : Retention.Pair)
  deriving DecidableEq

variable {Op : Type}

def Witness.inputs : Witness Op → List Source
  | .ordinary s => [s]
  | .fusion ss _ | .transformation _ ss _ => ss
  | .retention s t _ => [s, t]

def Witness.result : Witness Op → Head
  | .ordinary s => s.child.head
  | .fusion _ a | .transformation _ _ a => .single a
  | .retention _ _ p => .pair p

def permitted (k : Policy Op) (xs : List Child) : Witness Op → Bool
  | .ordinary s => decide (∃ a ∈ s.child.head.events, s.child.head = .single a)
  | .fusion ss a => decide (2 ≤ ss.length) && k.fuse xs ss a
  | .transformation op ss a => decide (ss ≠ []) && k.act xs op ss a
  | .retention s t p => decide (s.child.head = .single p.first ∧
      t.child.head = .single p.last) && k.keep xs s t p

def check (k : Policy Op) (xs : List Child) (w : Witness Op) : Bool :=
  decide (Based xs w.inputs) && permitted k xs w

inductive Forms (k : Policy Op) (xs : List Child) : Witness Op → Head → Prop where
  | ordinary {s : Source} {a : Attack} : xs[s.index]? = some s.child → s.child.head = .single a →
      Forms k xs (.ordinary s) (.single a)
  | fusion {ss : List Source} {a : Attack} : Based xs ss → 2 ≤ ss.length →
      k.fuse xs ss a = true → Forms k xs (.fusion ss a) (.single a)
  | transformation {op : Op} {ss : List Source} {a : Attack} : Based xs ss → ss ≠ [] →
      k.act xs op ss a = true → Forms k xs (.transformation op ss a) (.single a)
  | retention {s t : Source} {p : Retention.Pair} : s.index < t.index →
      xs[s.index]? = some s.child → xs[t.index]? = some t.child →
      s.child.head = .single p.first → t.child.head = .single p.last → k.keep xs s t p = true →
      Forms k xs (.retention s t p) (.pair p)

theorem check_iff (k : Policy Op) (xs : List Child) (w : Witness Op) (h : Head) :
    check k xs w = true ∧ w.result = h ↔ Forms k xs w h := by
  constructor
  · rintro ⟨ok, rfl⟩
    cases w with
    | ordinary s =>
      simp [check, Based, Witness.inputs, permitted] at ok
      obtain ⟨lookup, a, _, eq⟩ := ok
      rw [Witness.result, eq]
      exact .ordinary lookup eq
    | fusion ss a =>
      simp only [check, Witness.inputs, permitted, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact .fusion (of_decide_eq_true ok.1) ok.2.1 ok.2.2
    | transformation op ss a =>
      simp only [check, Witness.inputs, permitted, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact .transformation (of_decide_eq_true ok.1) ok.2.1 ok.2.2
    | retention s t p =>
      simp [check, Based, Witness.inputs, permitted] at ok
      exact .retention ok.1.1 ok.1.2.1 ok.1.2.2 ok.2.1.1 ok.2.1.2 ok.2.2
  · intro h
    cases h with
    | ordinary lookup eq => simp [check, Based, Witness.inputs, permitted, Witness.result,
        lookup, eq, Head.events]
    | fusion hs len ok =>
      simp only [check, Witness.inputs, permitted, Witness.result, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true hs, decide_eq_true len, ok⟩, trivial⟩
    | transformation hs ne ok =>
      simp only [check, Witness.inputs, permitted, Witness.result, Bool.and_eq_true]
      exact ⟨⟨decide_eq_true hs, decide_eq_true ne, ok⟩, trivial⟩
    | retention lt l r a b ok => simp [check, Based, Witness.inputs, permitted, Witness.result,
        lt, l, r, a, b, ok]

theorem origins {k : Policy Op} {xs : List Child} {w : Witness Op} {h : Head}
    (ok : Forms k xs w h) : Based xs w.inputs := by
  have test := ((check_iff k xs w h).mpr ok).1
  simp only [check, Bool.and_eq_true] at test
  exact of_decide_eq_true test.1

def accepted (k : Policy Op) (xs : List Child) (ws : List (Witness Op)) :=
  (ws.filter (check k xs)).map fun w ↦ (w, w.result)

theorem mem_accepted (k : Policy Op) (xs : List Child) (ws : List (Witness Op))
    (w : Witness Op) (h : Head) : (w, h) ∈ accepted k xs ws ↔ w ∈ ws ∧ Forms k xs w h := by
  simp [accepted, ← check_iff, and_assoc]

theorem fusion_sources {k : Policy Op} {xs : List Child} {ss : List Source}
    {a : Attack} {h : Head} (ok : Forms k xs (.fusion ss a) h) :
    ∃ s t rest, ss = s :: t :: rest ∧ s.index < t.index ∧
      xs[s.index]? = some s.child ∧ xs[t.index]? = some t.child := by
  cases ok with
  | fusion hs len _ =>
    match ss with
    | [] | [_] => simp at len
    | s :: t :: rest =>
      exact ⟨s, t, rest, rfl, (List.pairwise_cons.mp hs.1).1 _ (by simp),
        hs.2 _ (by simp), hs.2 _ (by simp)⟩

theorem unique_result {k : Policy Op} {xs : List Child} {w : Witness Op} {h g : Head}
    (a : Forms k xs w h) (b : Forms k xs w g) : h = g :=
  ((check_iff _ _ _ _).mpr a).2.symm.trans ((check_iff _ _ _ _).mpr b).2

theorem joint_iff (k : Policy Op) (xs : List Child) (ss ts : List Source) (op : Op)
    (a b : Attack) :
    (∃ h, Forms k xs (.fusion ss a) h ∧ Forms k xs (.transformation op ts b) h) ↔
      a = b ∧ Based xs ss ∧ 2 ≤ ss.length ∧ k.fuse xs ss a = true ∧
        Based xs ts ∧ ts ≠ [] ∧ k.act xs op ts b = true := by
  constructor
  · rintro ⟨_, hf, ht⟩
    cases hf with
    | fusion hs len f =>
      cases ht with
      | transformation ts ne act => exact ⟨rfl, hs, len, f, ts, ne, act⟩
  · rintro ⟨rfl, hs, len, f, ht, ne, act⟩
    exact ⟨_, .fusion hs len f, .transformation ht ne act⟩

theorem separates_retention {k : Policy Op} {xs : List Child} {w : Witness Op}
    {h : Head} (ok : Forms k xs w h) :
    h.events.length = 2 ↔ ∃ s t p, w = .retention s t p := by
  cases ok <;> simp [Head.events]

def branchSource (i : ℕ) (kind : Kind) (t : Tree) : Source := ⟨i, kind, .single t.head⟩

theorem binary_retention (k : Policy Op) (l r : Tree) (u v : Kind) :
    let s := branchSource 0 u l
    let t := branchSource 1 v r
    let xs := [s.child, t.child]
    let p := Retention.retain l r
    Forms k xs (.retention s t p) (.pair p) ↔ k.keep xs s t p = true := by
  simp [← check_iff, Witness.inputs, Witness.result, permitted, Based, branchSource,
    Retention.retain, check]

abbrev Distinguishes (k : Policy Op) (xs : List Child) (classify : Head → Bool) :=
  (∀ ss a h, Forms k xs (.fusion ss a) h → classify h = true) ∧
  (∀ op ss a h, Forms k xs (.transformation op ss a) h → classify h = false)

theorem distinguishable_iff (k : Policy Op) (xs : List Child) :
    (∃ classify, Distinguishes k xs classify) ↔
      ∀ ss ts op a, Based xs ss → 2 ≤ ss.length → k.fuse xs ss a = true →
        Based xs ts → ts ≠ [] → k.act xs op ts a = true → False := by
  constructor
  · rintro ⟨classify, fuse, act⟩ ss ts op a hs len hf ht ne ha
    have yes := fuse ss a _ (.fusion hs len hf)
    have no := act op ts a _ (.transformation ht ne ha)
    exact Bool.noConfusion (yes.symm.trans no)
  · intro disjoint
    classical
    refine ⟨fun h ↦ decide (∃ ss a, Forms k xs (.fusion ss a) h), ?_, ?_⟩
    · exact fun ss a h ok ↦ decide_eq_true ⟨ss, a, ok⟩
    intro op ts a h ok
    apply decide_eq_false
    rintro ⟨ss, b, hf⟩
    obtain ⟨rfl, hs, len, f, ht, ne, act⟩ := (joint_iff _ _ _ _ _ _ _).mp ⟨h, hf, ok⟩
    exact disjoint _ _ _ _ hs len f ht ne act

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example

def liftMelody (a : Attack) (n : ℤ) : Attack :=
  {a with melody := {a.melody with octave := a.melody.octave + n}}

def mix (a b : Attack) : Attack := {a with melody := b.melody}

def policy : Policy ℤ where
  fuse _ ss x := match ss.map (fun s ↦ s.child.head) with
    | [Head.single a, Head.single b] => decide (a.root = b.root ∧ x = mix a b)
    | _ => false
  act _ n ss x := match ss.map (fun s ↦ s.child.head) with
    | [Head.single a] => decide (n ≠ 0 ∧ x = liftMelody a n)
    | _ => false
  keep _ _ _ p := decide (p.first.root = 7 ∧ p.last.root = 0 ∧ p.first.tick < p.last.tick)

theorem keep_iff (xs : List Child) (s t : Source) (p : Retention.Pair) :
    policy.keep xs s t p = true ↔ Retention.Example.authentic p := by
  simp [policy, Retention.Example.authentic]

def one := branchSource 0 .regular (.event opening)
def upper := {inversion with melody := ⟨.E, 0, 5⟩}
def two := branchSource 1 .augmented (.event upper)
def three := branchSource 2 .regular (.event dominant)
def four := branchSource 3 .regular (.event closing)
def children := [one.child, two.child, three.child, four.child]

theorem ambiguity :
    let a := liftMelody opening 1
    check policy children (.fusion [one, two] a) = true ∧
    check policy children (.transformation 1 [one] a) = true ∧
    (.single a : Head) ∉ children.map Child.head ∧
    check policy children (.retention three four ⟨dominant, closing⟩) = true := by
  decide +kernel

theorem no_classifier : ¬ ∃ classify, Distinguishes policy children classify := by
  rintro ⟨classify, hf, ht⟩
  have yes := hf _ _ _ ((check_iff _ _ _ _).mp ⟨ambiguity.1, rfl⟩)
  have no := ht _ _ _ _ ((check_iff _ _ _ _).mp ⟨ambiguity.2.1, rfl⟩)
  exact Bool.noConfusion (yes.symm.trans no)

theorem rejected :
    let a := liftMelody opening 1
    check policy children (.fusion [one, one] opening) = false ∧
    check policy children (.fusion [two, one] (mix upper opening)) = false ∧
    check policy children (.transformation 1 [{one with index := 4}] a) = false ∧
    check policy children (.transformation 1 [{one with child := {one.child with
      kind := .augmented}}] a) = false ∧
    check policy children (.transformation 0 [one] opening) = false ∧
    check policy children (.retention one two ⟨opening, upper⟩) = false := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM.HeadFormation
