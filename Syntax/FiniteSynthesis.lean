import Syntax.Species
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! # Finite composition domains, named judgments and exact weighted optimization -/

namespace Musiclib.Syntax.FiniteSynthesis
open Musiclib.Core

/-- Keep the family's identity and every phrase boundary while evaluating the rules. -/
structure Candidate where
  family : String
  sections : List Voice
  deriving DecidableEq

def Candidate.voice (c : Candidate) : Voice := ⟨c.sections.flatMap Voice.events⟩

def Candidate.score (c : Candidate) (cantus : Voice) : Score := ⟨[cantus, c.voice]⟩

/-- Each phrase contains ordered slots. Each slot lists its admissible pitched or silent events,
including their exact individual durations. -/
structure Family where
  name : String
  phrases : List (List (List Event))

/-- Cartesian product in slot order. An empty candidate list makes the entire product empty. -/
def selections {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (selections xss).map (x :: ·)

def Family.candidates (f : Family) : List Candidate :=
  (selections (f.phrases.map fun slots => (selections slots).map Voice.mk)).map (Candidate.mk f.name)

/-- Hard rules are propositions with a decision procedure. A soft rule can inspect the entire
piece, including phrase boundaries, and returns its violation count. -/
inductive Rule where
  | hard (name : String) (holds : Voice → Candidate → Prop)
      (test : ∀ v c, Decidable (holds v c))
  | soft (name : String) (weight : Duration) (violations : Voice → Candidate → Nat)

def Rule.name : Rule → String | .hard n _ _ | .soft n _ _ => n

def Rule.accepts (v : Voice) (c : Candidate) : Rule → Prop
  | .hard _ holds _ => holds v c
  | .soft .. => True

instance (v : Voice) (c : Candidate) (r : Rule) : Decidable (r.accepts v c) :=
  match r with | .hard _ _ test => test v c | .soft .. => isTrue trivial

def Rule.cost (v : Voice) (c : Candidate) : Rule → Duration
  | .hard .. => 0
  | .soft _ weight violations => weight * (violations v c : ℕ)

/-- Import every legacy rule with its original severity, weight, and actual violation finder. -/
def Rule.ofLegacy (r : CounterpointRule) : Rule :=
  let findings := fun v (c : Candidate) => r.violations (CounterpointInput.ofVoices v c.voice)
  match r.severity with
  | .hard => .hard r.name (fun v c => findings v c = []) (fun _ _ => inferInstance)
  | .soft w => .soft r.name w (fun v c => (findings v c).length)

def legacyRules (set : CounterpointRuleSet) := set.rules.map Rule.ofLegacy

structure Problem where
  cantus : Voice
  low : ℤ
  high : ℤ
  families : List Family
  rules : List Rule

def Problem.domain (p : Problem) := p.families.flatMap Family.candidates

def Problem.inRange (p : Problem) (c : Candidate) : Bool :=
  c.voice.events.all fun e => decide (0 < e.duration) && match e with
    | .rest _ => true | .note pitch _ => decide (p.low ≤ pitch.chromatic ∧ pitch.chromatic ≤ p.high)

def Problem.Feasible (p : Problem) (c : Candidate) : Prop :=
  p.inRange c = true ∧ ∀ r ∈ p.rules, r.accepts p.cantus c

instance (p : Problem) (c : Candidate) : Decidable (p.Feasible c) :=
  inferInstanceAs (Decidable (_ ∧ ∀ r ∈ p.rules, r.accepts p.cantus c))

def Problem.cost (p : Problem) (c : Candidate) : Duration := (p.rules.map (Rule.cost p.cantus c)).sum

/-- Real-valued musical penalty. Each rational weight has an exact representation in the solver. -/
noncomputable def Problem.realCost (p : Problem) (c : Candidate) : ℝ :=
  (p.rules.map fun r => ((r.cost p.cantus c : ℚ) : ℝ)).sum

theorem Problem.realCost_eq (p : Problem) (c : Candidate) : p.realCost c = ((p.cost c : ℚ) : ℝ) := by
  unfold Problem.realCost Problem.cost
  generalize p.rules = rs
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- The independent checker compares against every admissible candidate in every template family. -/
def Problem.Optimal (p : Problem) (c : Candidate) : Prop :=
  c ∈ p.domain ∧ p.Feasible c ∧ ∀ other ∈ p.domain, p.Feasible other → p.cost c ≤ p.cost other

instance (p : Problem) (c : Candidate) : Decidable (p.Optimal c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ other ∈ p.domain, p.Feasible other → p.cost c ≤ p.cost other))

/-- A row index and exact claimed objective are the solver's entire certificate. -/
def Problem.verify (p : Problem) (index : Nat) (cost : Duration) : Bool :=
  match p.domain[index]? with
  | none => false
  | some c => decide (p.Optimal c ∧ p.cost c = cost)

theorem Problem.verify_sound {p : Problem} {index : Nat} {cost : Duration}
    (h : p.verify index cost = true) :
    ∃ c, p.domain[index]? = some c ∧ p.Optimal c ∧ p.cost c = cost := by
  unfold Problem.verify at h
  split at h
  · contradiction
  · rename_i c hc
    exact ⟨c, hc, of_decide_eq_true h⟩

/-- Mathematical rules can use arbitrary propositions and arbitrary real weights. -/
inductive RealRule where
  | hard (name : String) (holds : Voice → Candidate → Prop)
  | soft (name : String) (weight : ℝ) (violations : Voice → Candidate → Nat)

def RealRule.accepts (v : Voice) (c : Candidate) : RealRule → Prop
  | .hard _ holds => holds v c | .soft .. => True

noncomputable def RealRule.cost (v : Voice) (c : Candidate) : RealRule → ℝ
  | .hard .. => 0 | .soft _ w count => w * count v c

noncomputable def Rule.toReal : Rule → RealRule
  | .hard n holds _ => .hard n holds
  | .soft n w count => .soft n ((w : ℚ) : ℝ) count

@[simp] theorem Rule.accepts_toReal (v : Voice) (c : Candidate) (r : Rule) :
    r.toReal.accepts v c ↔ r.accepts v c := by cases r <;> rfl

@[simp] theorem Rule.cost_toReal (v : Voice) (c : Candidate) (r : Rule) :
    r.toReal.cost v c = ((r.cost v c : ℚ) : ℝ) := by cases r <;> simp [Rule.toReal,Rule.cost,RealRule.cost]

def Problem.FeasibleFor (p : Problem) (rs : List RealRule) (c : Candidate) : Prop :=
  p.inRange c = true ∧ ∀ r ∈ rs, r.accepts p.cantus c

noncomputable def Problem.costFor (p : Problem) (rs : List RealRule) (c : Candidate) : ℝ :=
  (rs.map (RealRule.cost p.cantus c)).sum

def Problem.OptimalFor (p : Problem) (rs : List RealRule) (c : Candidate) : Prop :=
  c ∈ p.domain ∧ p.FeasibleFor rs c ∧ ∀ d ∈ p.domain, p.FeasibleFor rs d → p.costFor rs c ≤ p.costFor rs d

@[simp] theorem Problem.feasible_embedding (p : Problem) (c : Candidate) :
    p.FeasibleFor (p.rules.map Rule.toReal) c ↔ p.Feasible c := by simp [Problem.FeasibleFor,Problem.Feasible]

@[simp] theorem Problem.cost_embedding (p : Problem) (c : Candidate) :
    p.costFor (p.rules.map Rule.toReal) c = ((p.cost c : ℚ) : ℝ) := by
  rw [← p.realCost_eq]
  simp [Problem.costFor,Problem.realCost,List.map_map,Function.comp_def]

theorem Problem.optimal_embedding (p : Problem) (c : Candidate) :
    p.OptimalFor (p.rules.map Rule.toReal) c ↔ p.Optimal c := by
  simp [Problem.OptimalFor,Problem.Optimal]

private theorem valid_cons (v : Voice) (c : Candidate) (r : CounterpointRule) (rs : List CounterpointRule) :
    ValidCounterpoint ⟨r::rs⟩ v c.voice ↔ (Rule.ofLegacy r).accepts v c ∧ ValidCounterpoint ⟨rs⟩ v c.voice := by
  rcases r with ⟨n,s,f⟩
  cases s with
  | hard => cases e : f (CounterpointInput.ofVoices v c.voice) <;>
      simp [ValidCounterpoint,CounterpointRuleSet.inspect,Rule.ofLegacy,Rule.accepts,e]
  | soft w => simp [ValidCounterpoint,CounterpointRuleSet.inspect,Rule.ofLegacy,Rule.accepts,List.all_map,Function.comp_def]

theorem valid_legacy_iff (rs : CounterpointRuleSet) (v : Voice) (c : Candidate) :
    ValidCounterpoint rs v c.voice ↔ ∀ r ∈ legacyRules rs, r.accepts v c := by
  rcases rs with ⟨rs⟩
  induction rs with
  | nil => simp [ValidCounterpoint,CounterpointRuleSet.inspect,legacyRules]
  | cons r rs ih => rw [valid_cons,ih]; simp [legacyRules]

/-- An optimum with all the legacy rules included supplies the original `CertifiedScore`
for the exact same voices, even when the search adds its own rules and phrase constraints. -/
def Problem.certifyLegacy {p : Problem} {c : Candidate} (rs : CounterpointRuleSet)
    (included : ∀ r ∈ legacyRules rs, r ∈ p.rules) (h : p.Feasible c) : CertifiedScore rs :=
  ⟨p.cantus,c.voice,(valid_legacy_iff rs p.cantus c).mpr (fun r hr => h.2 r (included r hr))⟩

@[simp] theorem Problem.certifyLegacy_score {p : Problem} {c : Candidate} (rs : CounterpointRuleSet)
    (included : ∀ r ∈ legacyRules rs, r ∈ p.rules) (h : p.Feasible c) :
    (Problem.certifyLegacy rs included h).toScore = c.score p.cantus := rfl

/-- The row certificate exposes a computable candidate and score, with domain membership,
hard feasibility, exact cost and global optimality certified in the kernel. -/
structure Solution (p : Problem) where
  candidate : Candidate
  optimal : p.Optimal candidate

def Solution.score {p : Problem} (s : Solution p) := s.candidate.score p.cantus

def Problem.solutionAt (p : Problem) (i : Nat) (w : Duration) (h : p.verify i w = true) : Solution p :=
  match eq : p.domain[i]? with
  | some c => ⟨c,by
      have valid : p.Optimal c ∧ p.cost c = w := of_decide_eq_true (by simpa [Problem.verify,eq] using h)
      exact valid.1⟩
  | none => False.elim (by simp [Problem.verify,eq] at h)

end Musiclib.Syntax.FiniteSynthesis
