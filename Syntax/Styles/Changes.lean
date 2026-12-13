import Syntax.Styles.ModernJazz
import Mathlib.Logic.Relation

namespace Musiclib.Syntax.Jazz.Changes

theorem target_inj (d : Direction) (r : PC) (i j : ZMod 3) :
    target d r i = target d r j ↔ i = j := by
  cases d with
  | ascending => exact (coltrane_cycle r (-i) (-j)).1.trans neg_inj
  | descending => exact (coltrane_cycle r i j).1

theorem period_iff (d : Direction) (r : PC) (i : ZMod 3) (n : ℕ) :
    target d r (i + n) = target d r i ↔ 3 ∣ n := by
  rw [target_inj, add_eq_left, ZMod.natCast_eq_zero_iff]

theorem first_return (d : Direction) (r : PC) (i : ZMod 3) :
    target d r (i + 3) = target d r i ∧
    ∀ n : ℕ, 0 < n → target d r (i + n) = target d r i → 3 ≤ n := by
  refine ⟨(period_iff d r i 3).mpr (dvd_refl _), ?_⟩
  intro n hn eq
  exact Nat.le_of_dvd hn ((period_iff d r i n).mp eq)

def applied : ℕ → PC → List Chord
  | 0, _ => []
  | n+1, r => applied n (r+7) ++ [⟨r+7,.dominant7⟩]

inductive Leads : List Chord → PC → Prop where
  | nil (r) : Leads [] r
  | snoc {xs r} : Leads xs (r+7) → Leads (xs ++ [⟨r+7,.dominant7⟩]) r

theorem applied_leads (n : ℕ) (r : PC) : Leads (applied n r) r := by
  induction n generalizing r with
  | zero => exact .nil _
  | succ n ih => exact .snoc (ih _)

theorem leads_iff (xs : List Chord) (r : PC) : Leads xs r ↔ xs = applied xs.length r := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | snoc _ ih =>
      rw [List.length_append, List.length_singleton, applied, ← ih]
  intro h
  exact (congrArg (fun ys ↦ Leads ys r) h).mpr (applied_leads xs.length r)

def tonic (r : PC) : Chord := ⟨r,.major7⟩

inductive Plan where
  | cadence
  | secondary (n : ℕ)
  | mixture
  | tour (d : Direction) (n : ℕ)

def play (r : PC) : Plan → List Chord
  | .cadence => bridge r
  | .secondary n => applied (n+1) r ++ [tonic r]
  | .mixture => [⟨r+5,.minor7⟩,⟨r+7,.dominant7⟩,tonic r]
  | .tour d n =>
    (List.range n).flatMap (fun i ↦ bridge (target d r i)) ++ bridge (target d r n)

theorem borrowed_sixth : ∀ r : PC,
    r+8 ∈ content ⟨r+5,.minor7⟩ [] ∧ r+8 ∉ content ⟨r+5,.major7⟩ [] := by decide +kernel

def Closed : Plan → Prop
  | .tour _ n => 3 ∣ n
  | _ => True

theorem play_iff (r : PC) (p : Plan) : (play r p).getLast? = some (tonic r) ↔ Closed p := by
  cases p with
  | cadence | mixture => exact iff_true_intro rfl
  | secondary n => exact iff_true_intro List.getLast?_concat
  | tour d n =>
    rw [play, List.getLast?_append]
    change some (tonic (target d r n)) = some (tonic r) ↔ 3 ∣ n
    have eq : target d r 0 = r := by simp [target, center]
    have h := period_iff d r 0 n
    rw [zero_add, eq] at h
    exact ⟨fun hl ↦ h.mp (congrArg Chord.root (Option.some.inj hl)),
      fun hr ↦ congrArg (fun k ↦ some (tonic k)) (h.mpr hr)⟩

def Replace (r : PC) (p : Plan) (xs ys : List Chord) :=
  Closed p ∧ ∃ pre, xs = pre ++ [tonic r] ∧ ys = pre ++ play r p

theorem exists_iff (r : PC) (p : Plan) (xs : List Chord) :
    (∃ ys, Replace r p xs ys) ↔ xs.getLast? = some (tonic r) ∧ Closed p := by
  constructor
  · rintro ⟨ys, hp, pre, rfl, _⟩
    exact ⟨List.getLast?_concat, hp⟩
  rintro ⟨last, hp⟩
  obtain ⟨pre, eq⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨_, hp, pre, eq, rfl⟩

theorem resolves {r : PC} {p : Plan} {xs ys : List Chord} (h : Replace r p xs ys) :
    ys.getLast? = some (tonic r) := by
  obtain ⟨hp, pre, _, rfl⟩ := h
  rw [List.getLast?_append, (play_iff r p).mpr hp]
  rfl

theorem follows_iff {r : PC} {p : Plan} {xs ys : List Chord} (h : Replace r p xs ys)
    (k : PC) (q : Plan) : (∃ zs, Replace k q ys zs) ↔ r = k ∧ Closed q := by
  rw [exists_iff, resolves h]
  simp [tonic]

abbrev Step (xs ys : List Chord) := ∃ r p, Replace r p xs ys

theorem preserves {xs ys : List Chord} (h : Relation.ReflTransGen Step xs ys)
    (pre post : List Chord) : (pre ++ ys ++ post).getLast? = (pre ++ xs ++ post).getLast? := by
  have last : ys.getLast? = xs.getLast? := by
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨r,p,h⟩ := step
      exact (resolves h).trans (((exists_iff r p _).mp ⟨_,h⟩).1.symm.trans ih)
  simp only [List.getLast?_append, last]

theorem chart : play 3 (.tour .ascending 2) = cycle .ascending 3 ∧
    (play 3 (.tour .ascending 2)).getLast? = some (tonic 11) ∧
    (play 3 (.tour .ascending 3)).getLast? = some (tonic 3) ∧
    play 0 (.secondary 1) = [⟨2,.dominant7⟩,⟨7,.dominant7⟩,tonic 0] := by decide +kernel

theorem consecutive :
    let xs := play 0 .mixture
    Replace 0 .mixture [tonic 0] xs ∧ (∃ ys, Replace 0 .cadence xs ys) ∧
    ¬ (∃ ys, Replace 7 .cadence xs ys) ∧ ¬ (∃ ys, Replace 0 (.tour .ascending 2) xs ys) := by
  have h : Replace 0 .mixture [tonic 0] (play 0 .mixture) := ⟨trivial, [], rfl, rfl⟩
  refine ⟨h, (follows_iff h _ _).mpr ⟨rfl, trivial⟩, ?_, ?_⟩
  · rw [follows_iff h]
    exact fun t ↦ (by decide : (0 : PC) ≠ 7) t.1
  rw [follows_iff h]
  exact fun t ↦ (by decide : ¬3 ∣ (2 : ℕ)) t.2

end Musiclib.Syntax.Jazz.Changes
