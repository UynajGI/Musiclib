import Syntax.Phrase.Transform

namespace Musiclib.Syntax.Phrase.Edit
open Musiclib.Core Musiclib.Syntax.Fugue

variable {α : Type} [DecidableEq α]

inductive Aligned : List α → List α → List Step → Prop where
  | done : Aligned [] [] []
  | both {xs ys p} (x y : α) : Aligned xs ys p → Aligned (x :: xs) (y :: ys) (pair x y :: p)
  | erase {xs ys p} (x : α) : Aligned xs ys p → Aligned (x :: xs) ys (.erase :: p)
  | insert {xs ys p} (y : α) : Aligned xs ys p → Aligned xs (y :: ys) (.insert :: p)

def cost : List Step → ℕ
  | [] => 0
  | s :: p => cost p + charge s

def scripts : List α → List α → List (List Step)
  | [], [] => [[]]
  | [], _ :: ys => (scripts [] ys).map (.insert :: ·)
  | _ :: xs, [] => (scripts xs []).map (.erase :: ·)
  | x :: xs, y :: ys =>
    (scripts xs ys).map (pair x y :: ·) ++
    (scripts xs (y :: ys)).map (.erase :: ·) ++
    (scripts (x :: xs) ys).map (.insert :: ·)
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp_wf <;> omega

theorem sound (xs ys : List α) (p : List Step) (h : p ∈ scripts xs ys) : Aligned xs ys p := by
  induction xs generalizing ys p with
  | nil =>
    induction ys generalizing p with
    | nil => simp [scripts] at h; subst p; exact .done
    | cons y ys ih =>
      rw [scripts, List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact .insert y (ih q hq)
  | cons x xs ih =>
    induction ys generalizing p with
    | nil =>
      rw [scripts, List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact .erase x (ih [] q hq)
    | cons y ys jh =>
      rw [scripts] at h
      simp only [List.mem_append, List.mem_map] at h
      rcases h with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
      · exact .both x y (ih ys q hq)
      · exact .erase x (ih _ q hq)
      · exact .insert y (jh q hq)

theorem Aligned.complete {xs ys : List α} {p : List Step} (h : Aligned xs ys p) :
    p ∈ scripts xs ys := by
  induction h with
  | done => simp [scripts]
  | both x y _ ih =>
    rw [scripts]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ih))
  | @erase xs ys p x _ ih =>
    cases ys with
    | nil => rw [scripts]; exact List.mem_map_of_mem ih
    | cons y ys =>
      rw [scripts]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))
  | @insert xs ys p y _ ih =>
    cases xs with
    | nil => rw [scripts]; exact List.mem_map_of_mem ih
    | cons x xs => rw [scripts]; exact List.mem_append_right _ (List.mem_map_of_mem ih)

def bounded (xs ys : List α) (k : ℕ) := (scripts xs ys).filter fun p ↦ decide (cost p ≤ k)

theorem mem_bounded (xs ys : List α) (k : ℕ) (p : List Step) :
    p ∈ bounded xs ys k ↔ Aligned xs ys p ∧ cost p ≤ k := by
  rw [bounded, List.mem_filter, decide_eq_true_eq]
  exact and_congr ⟨sound xs ys p, Aligned.complete⟩ Iff.rfl

theorem Aligned.lower {xs ys : List α} {p : List Step} (h : Aligned xs ys p) :
    distance xs ys ≤ cost p := by
  induction h with
  | done => simp [distance, cost]
  | both x y _ ih =>
    rw [distance, cost]
    exact le_trans (min_le_left _ _) (Nat.add_le_add_right ih _)
  | @erase xs ys p x _ ih =>
    cases ys with
    | nil =>
      have e : distance xs [] = xs.length := by cases xs <;> simp [distance]
      rw [e] at ih
      simpa [distance, cost, charge] using ih
    | cons y ys =>
      rw [distance, cost]
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Nat.add_le_add_right ih 1))
  | @insert xs ys p y _ ih =>
    cases xs with
    | nil => simpa [distance, cost, charge] using ih
    | cons x xs =>
      rw [distance, cost]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Nat.add_le_add_right ih 1))

theorem attained (xs ys : List α) : ∃ p, Aligned xs ys p ∧ cost p = distance xs ys := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => exact ⟨[], .done, by simp [cost, distance]⟩
    | cons y ys ih =>
      obtain ⟨p, hp, ep⟩ := ih
      exact ⟨_, .insert y hp, by simp [cost, charge, ep, distance]⟩
  | cons x xs ih =>
    induction ys with
    | nil =>
      obtain ⟨p, hp, ep⟩ := ih []
      have e : distance xs [] = xs.length := by cases xs <;> simp [distance]
      exact ⟨_, .erase x hp, by rw [cost, ep, e, distance]; rfl⟩
    | cons y ys jh =>
      obtain ⟨a, ha, ea⟩ := ih ys
      obtain ⟨b, hb, eb⟩ := ih (y :: ys)
      obtain ⟨c, hc, ec⟩ := jh
      rw [distance, ← ea, ← eb, ← ec]
      by_cases h : cost a + charge (pair x y) ≤ min (cost b + 1) (cost c + 1)
      · exact ⟨_, .both x y ha, (min_eq_left h).symm⟩
      rw [min_eq_right (le_of_not_ge h)]
      rcases le_total (cost b + 1) (cost c + 1) with hbc | hcb
      · exact ⟨_, .erase x hb, (min_eq_left hbc).symm⟩
      · exact ⟨_, .insert y hc, (min_eq_right hcb).symm⟩

theorem distance_iff (xs ys : List α) (k : ℕ) :
    distance xs ys ≤ k ↔ ∃ p, Aligned xs ys p ∧ cost p ≤ k := by
  obtain ⟨p, hp, ep⟩ := attained xs ys
  exact ⟨fun h ↦ ⟨p, hp, ep.le.trans h⟩, fun ⟨_, h, hk⟩ ↦ h.lower.trans hk⟩

theorem window_iff (m v : Voice) (budget start size : ℕ) :
    (start, size) ∈ editOccurrences m v budget ↔ start + size ≤ v.events.length ∧
      ∃ p, Aligned m.events (window v start size).events p ∧ cost p ≤ budget := by
  rw [editOccurrence_iff, eventEditCost, distance_iff]
  exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩

def advance (a : ℕ × Step) := (a.1 + 1, a.2)

def link : List Step → ℕ → Option (ℕ × Step)
  | [], _ => none
  | .erase :: p, j => (link p j).map advance
  | .insert :: _, 0 => none
  | .insert :: p, j + 1 => link p j
  | .keep :: _, 0 => some (0, .keep)
  | .replace :: _, 0 => some (0, .replace)
  | .keep :: p, j + 1 | .replace :: p, j + 1 => (link p j).map advance

def origin (p : List Step) (j : ℕ) := (link p j).map Prod.fst

theorem Aligned.correspondence {xs ys : List α} {p : List Step} (h : Aligned xs ys p)
    (j i : ℕ) (s : Step) (e : link p j = some (i, s)) :
    ∃ x y, xs[i]? = some x ∧ ys[j]? = some y ∧ pair x y = s := by
  induction h generalizing j i with
  | done => simp [link] at e
  | erase x _ ih =>
    rw [link, Option.map_eq_some_iff] at e
    obtain ⟨⟨k, t⟩, hk, eq⟩ := e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    simpa using ih j k hk
  | insert y _ ih =>
    cases j with
    | zero => simp [link] at e
    | succ j => simpa using ih j i e
  | @both xs ys p x y _ ih =>
    cases j with
    | zero =>
      have eq : (0, pair x y) = (i, s) := by
        by_cases hxy : x = y <;> simpa only [pair, hxy, ite_true, ite_false, link,
          Option.some.injEq] using e
      exact ⟨x, y, by rw [← (Prod.mk.inj eq).1]; rfl, rfl, (Prod.mk.inj eq).2⟩
    | succ j =>
      have q : (link p j).map advance = some (i, s) := by
        unfold pair at e
        split at e <;> exact e
      obtain ⟨⟨k, t⟩, hk, eq⟩ := Option.map_eq_some_iff.mp q
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      simpa using ih j k hk

def matchesFor (g : Motive.Transform) (xs ys : Subject) (k : ℕ) :=
  bounded (Motive.act g xs) ys k

theorem original (g : Motive.Transform) (xs ys : Subject) (k : ℕ) (p : List Step)
    (hp : p ∈ matchesFor g xs ys k) (j i : ℕ) (s : Step) (e : link p j = some (i, s)) :
    ∃ x y, xs[Motive.source g.backward xs.length i]? = some x ∧ ys[j]? = some y ∧
      pair (Motive.atNote g x) y = s := by
  obtain ⟨z, y, hz, hy, he⟩ := ((mem_bounded _ _ _ _).mp hp).1.correspondence j i s e
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp hz
  have hs : i < xs.length := by simpa only [Motive.size] using hi
  refine ⟨xs[Motive.source g.backward xs.length i]'(Motive.valid_source _ hs), y,
    List.getElem?_eq_getElem _, hy, ?_⟩
  rwa [← hi', Motive.position g xs i hs] at he

theorem pair_iff (x y : α) : (pair x y = .keep ↔ x = y) ∧ (pair x y = .replace ↔ x ≠ y) := by
  by_cases h : x = y <;> simp [pair, h]

theorem Aligned.append {a b c d : List α} {p q : List Step}
    (h : Aligned a b p) (g : Aligned c d q) : Aligned (a ++ c) (b ++ d) (p ++ q) := by
  induction h with
  | done => exact g
  | both x y _ ih => exact .both x y ih
  | erase x _ ih => exact .erase x ih
  | insert y _ ih => exact .insert y ih

theorem preserve (a : List α) : Aligned a a (List.replicate a.length .keep) := by
  induction a with
  | nil => exact .done
  | cons x a ih => simpa [List.replicate_succ, pair] using Aligned.both x x ih

theorem removeAll (a : List α) : Aligned a [] (List.replicate a.length .erase) := by
  induction a with
  | nil => exact .done
  | cons x a ih => simpa [List.replicate_succ] using Aligned.erase x ih

theorem addAll (a : List α) : Aligned [] a (List.replicate a.length .insert) := by
  induction a with
  | nil => exact .done
  | cons x a ih => simpa [List.replicate_succ] using Aligned.insert x ih

theorem truncate (a b c : List α) : Aligned (a ++ b ++ c) b
    (List.replicate a.length .erase ++ List.replicate b.length .keep ++
      List.replicate c.length .erase) := by
  simpa only [List.nil_append, List.append_nil] using
    ((removeAll a).append (preserve b)).append (removeAll c)

theorem expand (a b c : List α) : Aligned b (a ++ b ++ c)
    (List.replicate a.length .insert ++ List.replicate b.length .keep ++
      List.replicate c.length .insert) := by
  simpa only [List.nil_append, List.append_nil] using
    ((addAll a).append (preserve b)).append (addAll c)

theorem insertAt (a b c : List α) : Aligned (a ++ c) (a ++ b ++ c)
    (List.replicate a.length .keep ++ List.replicate b.length .insert ++
      List.replicate c.length .keep) := by
  simpa only [List.append_nil] using ((preserve a).append (addAll b)).append (preserve c)

def allMatches (g : Motive.Transform) (xs ys : Subject) (k : ℕ) : List (ℕ × ℕ × List Step) :=
  (List.range (ys.length + 1)).flatMap fun a ↦
    (List.range (ys.length - a + 1)).flatMap fun n ↦
      (matchesFor g xs ((ys.drop a).take n) k).map fun p ↦ (a, n, p)

theorem allMatches_iff (g : Motive.Transform) (xs ys : Subject) (k a n : ℕ) (p : List Step) :
    (a, n, p) ∈ allMatches g xs ys k ↔ a + n ≤ ys.length ∧
      Aligned (Motive.act g xs) ((ys.drop a).take n) p ∧ cost p ≤ k := by
  simp only [allMatches, List.mem_flatMap, List.mem_range, List.mem_map, matchesFor,
    mem_bounded, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ha, _, hn, _, hp, rfl, rfl, rfl⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨a, by omega, n, by omega, p, hp, rfl, rfl, rfl⟩

theorem window_position (g : Motive.Transform) (xs ys : Subject) (k a n : ℕ) (p : List Step)
    (hp : (a, n, p) ∈ allMatches g xs ys k) (j i : ℕ) (s : Step) (e : link p j = some (i, s)) :
    j < n ∧ ∃ x y, xs[Motive.source g.backward xs.length i]? = some x ∧
      ys[a + j]? = some y ∧ pair (Motive.atNote g x) y = s := by
  have h := (allMatches_iff g xs ys k a n p).mp hp
  obtain ⟨x, y, hx, hy, he⟩ := original g xs ((ys.drop a).take n) k p
    ((mem_bounded _ _ _ _).mpr h.2) j i s e
  have hj := (List.getElem?_eq_some_iff.mp hy).choose
  rw [List.length_take] at hj
  have hjn := lt_of_lt_of_le hj (min_le_left _ _)
  refine ⟨hjn, x, y, hx, ?_, he⟩
  simpa [List.getElem?_take, hjn, List.getElem?_drop] using hy

theorem repeated :
    let c : Motive.Tone := (⟨.C, 0, 4⟩, 1)
    bounded [c, c] [c] 0 = [] ∧ [.keep, .erase] ∈ bounded [c, c] [c] 1 ∧
    [.erase, .keep] ∈ bounded [c, c] [c] 1 ∧ origin [.keep, .erase] 0 = some 0 ∧
    origin [.erase, .keep] 0 = some 1 ∧ bounded ([] : Subject) [] 0 = [[]] := by
  decide +kernel

theorem backward_edit :
    let c : Motive.Tone := (⟨.C, 0, 4⟩, 1)
    let d : Motive.Tone := (⟨.D, 0, 4⟩, 1)
    let g := { Motive.identity with backward := true }
    (1, 2, [.keep, .replace]) ∈ allMatches g [c, d] [c, d, d] 1 ∧
    (1, 2, [.keep, .replace]) ∉ allMatches g [c, d] [c, d, d] 0 ∧
    (3, 0, [.erase, .erase]) ∈ allMatches g [c, d] [c, d, d] 2 ∧
    link [.keep, .replace] 1 = some (1, .replace) ∧ Motive.source g.backward 2 1 = 0 ∧
    origin [.keep, .insert, .keep] 1 = none ∧ origin [.keep, .insert, .keep] 2 = some 1 := by
  simp only [allMatches_iff, ← mem_bounded]
  decide +kernel

theorem charge_pos {s : Step} (h : s ≠ .keep) : 0 < charge s := by
  cases s <;> simp [charge] at h ⊢

theorem cost_pos_of_mem {p : List Step} (h : ∃ s ∈ p, s ≠ .keep) : 0 < cost p := by
  obtain ⟨s, hs, hne⟩ := h
  induction p with
  | nil => simp at hs
  | cons t p ih =>
    rw [cost]
    by_cases e : s = t
    · subst t
      have hc := charge_pos hne
      omega
    · have hp : s ∈ p := by simpa [e] using hs
      have hc := ih hp
      omega

theorem cost_append (p q : List Step) : cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => simp [cost]
  | cons s p ih =>
    simp only [List.cons_append, cost]
    rw [ih]
    omega

theorem cost_replicate (n : ℕ) (s : Step) : cost (List.replicate n s) = n * charge s := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [List.replicate_succ, cost, ih, Nat.succ_mul]

theorem cost_truncate (a b c : List α) :
    cost (List.replicate a.length .erase ++ List.replicate b.length .keep ++
      List.replicate c.length .erase) = a.length + c.length := by
  simp [cost_append, cost_replicate, charge]

theorem cost_expand (a b c : List α) :
    cost (List.replicate a.length .insert ++ List.replicate b.length .keep ++
      List.replicate c.length .insert) = a.length + c.length := by
  simp [cost_append, cost_replicate, charge]

theorem cost_insertAt (a b c : List α) :
    cost (List.replicate a.length .keep ++ List.replicate b.length .insert ++
      List.replicate c.length .keep) = b.length := by
  simp [cost_append, cost_replicate, charge]

theorem Aligned.zero {xs ys : List α} {p : List Step} (h : Aligned xs ys p)
    (e : cost p = 0) : xs = ys ∧ p = List.replicate xs.length .keep := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | both x y _ ih =>
    by_cases eq : x = y
    · subst y
      simp [cost, pair, charge] at e
      obtain ⟨rfl, rfl⟩ := ih e
      simp [pair, List.replicate_succ]
    · simp [cost, pair, eq, charge] at e
  | erase x _ _ => simp [cost, charge] at e
  | insert y _ _ => simp [cost, charge] at e

theorem zero_budget (xs ys : List α) (p : List Step) :
    p ∈ bounded xs ys 0 ↔ xs = ys ∧ p = List.replicate xs.length .keep := by
  rw [mem_bounded]
  constructor
  · exact fun ⟨h, e⟩ ↦ h.zero (Nat.eq_zero_of_le_zero e)
  · rintro ⟨rfl, rfl⟩
    exact ⟨preserve xs, by simp [cost_replicate, charge]⟩

theorem origin_valid {xs ys : List α} {p : List Step} (h : Aligned xs ys p)
    {j i : ℕ} {s : Step} (e : link p j = some (i, s)) : i < xs.length := by
  obtain ⟨x, y, hx, _, _⟩ := h.correspondence j i s e
  exact (List.getElem?_eq_some_iff.mp hx).choose

theorem empty_budget (k : ℕ) : bounded ([] : List α) [] k = [[]] := by
  simp [bounded, scripts, cost]

end Musiclib.Syntax.Phrase.Edit
