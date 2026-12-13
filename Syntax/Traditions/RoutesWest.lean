import Syntax.Global.Sayr
import Syntax.Traditions.Turkish
import Syntax.Traditions.Persian

namespace Musiclib.Syntax.Traditions.RoutesWest
open Musiclib.Global.Maqam Musiclib.Syntax.Global.Sayr Modal

variable {g : Grid} {n : ℕ}

def link (R : RuleSet g n) (i j : Fin n) (p : PC g) :=
  (i,j) ∈ R.edges ∧ p ∈ (R.mode i).scale ∧ p ∈ (R.mode j).scale

def via {X : Type} (L : Fin n → Fin n → X → Prop) (z : Fin n) :
    Fin n → List (X × Fin n) → Prop
  | i, [] => i = z
  | i, (p,j) :: xs => L i j p ∧ via L z j xs

theorem transport {X : Type} (R : RuleSet g n) (L : Fin n → Fin n → X → Prop)
    (f : PC g → X) :
    (∀ z i xs, walk R z i xs = true ↔ via L z i (xs.map fun a ↦ (f a.1,a.2))) ↔
    ∀ i j p, link R i j p ↔ L i j (f p) := by
  constructor
  · intro h i j p
    have h' := h j i [(p,j)]
    simpa [link, walk, via] using h'
  · intro h z i xs
    induction xs generalizing i with
    | nil => simp [walk, via]
    | cons a xs ih =>
      obtain ⟨p,j⟩ := a
      change (decide ((i,j) ∈ R.edges ∧ p ∈ (R.mode i).scale ∧
        p ∈ (R.mode j).scale) && walk R z j xs) = true ↔
        L i j (f p) ∧ via L z j (xs.map fun a ↦ (f a.1,a.2))
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      exact and_congr (h i j p) Iff.rfl

theorem pivot_limits : 10 ∈ (route24.mode 0).scale ∩ (route24.mode 2).scale ∧
    walk route24 2 0 [(10,2)] = false ∧ walk route24 1 0 [(14,1)] = true ∧
    walk route24 2 0 [(14,1)] = false := by decide +kernel

def arabic : ℤ → PC .comma := fun x ↦
  if x = 17 then 16 else if x = 48 then 47 else if x = 44 then 40 else x

theorem common (f : ℤ → PC .comma)
    (h : ∀ x ∈ Turkish.rast, f x ∈ rast53.scale)
    (k : ∀ x ∈ Turkish.acemli, f x ∈ rast53.scale)
    {t : ℤ} {a b c : Turkish.Melody} (e : Turkish.seyir t a b c = true) :
    ∀ x ∈ heights (relative t a) ++ heights (relative t b) ++ heights (relative t c),
      f x ∈ rast53.scale := by
  simp only [Turkish.seyir, Turkish.rises, Turkish.returns, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (ha | hb) | hc
  · exact h x (e.1.1.1.2 x ha)
  · exact h x (e.1.2.1.2 x hb)
  · rcases e.2.2 with a' | b'
    · exact h x (a'.1 x hc)
    · exact k x (b'.1 x hc)

theorem coverage : (∀ x ∈ Turkish.rast, arabic x ∈ rast53.scale) ∧
    (∀ x ∈ Turkish.acemli, arabic x ∈ rast53.scale) := by
  rw [Turkish.rast_pitches.1, Turkish.rast_pitches.2.1]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  decide +kernel

theorem forud_shift (t d : ℤ) (p : Persian.Melody) :
    Persian.forud (t+d) (shift d p) = Persian.forud t p := by simp [Persian.forud]

def down : Persian.Melody := [⟨8,1⟩,⟨3,1⟩,⟨0,1⟩]
def turn : Persian.Melody := [⟨3,1⟩,⟨8,1⟩,⟨0,1⟩]

theorem order_matters : (classes down).toFinset = (classes turn).toFinset ∧
    (heights down).getLast? = (heights turn).getLast? ∧
    Persian.forud 0 down = true ∧ Persian.forud 0 turn = false := by decide +kernel

inductive Shash where | instrumental | nasrOne | nasrTwo deriving DecidableEq
inductive Muqam where | chong | dastan | meshrep deriving DecidableEq

def expand {A : Type} (xs : List (A × List ℕ)) :=
  xs.flatMap fun a ↦ (a.1, none) :: a.2.map fun t ↦ (a.1, some t)

def headers {A : Type} (ys : List (A × Option ℕ)) :=
  ys.filterMap fun a ↦ if a.2.isNone then some a.1 else none

theorem ordered {A : Type} (xs : List (A × List ℕ)) : headers (expand xs) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨s,ts⟩ := a
    have empty : headers (ts.map fun t ↦ (s,some t)) = [] := by
      induction ts with
      | nil => rfl
      | cons t ts h => simpa [headers] using h
    unfold headers at empty ih ⊢
    simp only [expand] at ih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.filterMap_cons, List.filterMap_append,
      empty, ih, List.nil_append, List.map_cons] <;> rfl

theorem final_section {A : Type} (xs : List (A × List ℕ)) (a : A) (ts : List ℕ) :
    (headers (expand (xs ++ [(a,ts)]))).getLast? = some a := by simp [ordered]

def fitsCycle (n : ℕ) (ts : List ℕ) := 0 < n ∧ n ∣ ts.sum

theorem cycle_transfer (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∀ ts, fitsCycle n ts → fitsCycle m ts) ↔ m ∣ n := by
  constructor
  · intro h; simpa using (h [n] ⟨hn, by simp⟩).2
  · exact fun h _ e ↦ ⟨hm, h.trans e.2⟩

theorem suite_example :
    headers (expand [(Shash.instrumental,[2]),(.nasrOne,[3]),(.nasrTwo,[3])]) =
      [.instrumental,.nasrOne,.nasrTwo] ∧
    headers (expand [(Muqam.chong,[2]),(.dastan,[4]),(.meshrep,[4])]) =
      [.chong,.dastan,.meshrep] ∧ fitsCycle 3 [3] ∧ ¬ fitsCycle 4 [3] := by
  rw [ordered, ordered]
  unfold fitsCycle
  decide

end Musiclib.Syntax.Traditions.RoutesWest
