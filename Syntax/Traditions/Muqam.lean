import Syntax.Traditions.RoutesWest

namespace Musiclib.Syntax.Traditions.Muqam2018

open Musiclib.Syntax.Traditions.RoutesWest

inductive Pace where | slow | medium | fast deriving DecidableEq

def pace : Muqam → Pace → Prop
  | .chong, p => p = .slow ∨ p = .medium
  | .dastan, p => p = .medium
  | .meshrep, p => p = .fast

abbrev Sections := List (Muqam × List ℕ)

def enters (xs : Sections) (s : Muqam) (p : Pace) :=
  (headers (expand xs)).head? = some s ∧ pace s p

theorem after_intro (s : Muqam) (p : Pace) (n : ℕ) :
    enters [(s,[n])] s p ↔ pace s p := by simp [enters, ordered]

theorem fast_entry (xs : Sections) (s : Muqam) :
    enters xs s .fast ↔ s = .meshrep ∧ (headers (expand xs)).head? = some .meshrep := by
  cases s <;> simp [enters, pace]

theorem shash_entry (f : Muqam → Shash) (hf : Function.Injective f)
    (ho : f .chong = .instrumental) (cycle : Shash → ℕ)
    (xs : Sections) (s : Muqam) (p : Pace) (he : enters xs s p)
    (hs : (shashForm cycle).complete (xs.map fun q ↦ (f q.1, q.2))) :
    s = .chong ∧ p ≠ .fast := by
  obtain ⟨head, hp⟩ := he
  rw [ordered] at head
  have order : (xs.map Prod.fst).map f = [.instrumental,.nasrOne,.nasrTwo] := by
    simpa [List.map_map, Function.comp_def, shashForm] using hs.1
  have h := congrArg List.head? order
  rw [List.head?_map, head] at h
  have eq : s = .chong := hf ((Option.some.inj h).trans ho.symm)
  subst s
  exact ⟨rfl, by intro e; subst p; simp [pace] at hp⟩

theorem selected_not_full (f : Muqam → Shash) (hf : Function.Injective f)
    (ho : f .chong = .instrumental) (cycle : Shash → ℕ) (n : ℕ) (xs : Sections) :
    enters ((.meshrep,[n]) :: xs) .meshrep .fast ∧
      ¬ (shashForm cycle).complete (((Muqam.meshrep,[n]) :: xs).map fun q ↦ (f q.1,q.2)) := by
  have he : enters ((.meshrep,[n]) :: xs) .meshrep .fast := by simp [enters, ordered, pace]
  exact ⟨he, fun h ↦ (shash_entry f hf ho cycle _ _ _ he h).2 rfl⟩

inductive Boundary where | slowFree | metered (bars : ℕ) deriving DecidableEq

inductive Event where
  | item (q : Muqam × Option ℕ)
  | close (b : Boundary)

def project : Event → Option (Muqam × Option ℕ)
  | .item q => some q
  | .close _ => none

def perform (xs : Sections) (b : Option Boundary) :=
  (expand xs).map Event.item ++ b.toList.map Event.close

theorem recover (xs : Sections) (b : Option Boundary) :
    (perform xs b).filterMap project = expand xs := by
  have body (ys : List (Muqam × Option ℕ)) : (ys.map Event.item).filterMap project = ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [project, ih]
  rw [perform, List.filterMap_append, body]
  cases b <;> simp [project]

theorem section_order (xs : Sections) (b : Option Boundary) :
    headers ((perform xs b).filterMap project) = xs.map Prod.fst := by
  rw [recover, ordered]

def ends (ys : List Event) (t : ℕ) :=
  ys.getLast? = some (.close .slowFree) ∧
  (ys.filterMap project).getLast? = some (.meshrep, some t)

theorem boundary_iff (xs : Sections) (b : Option Boundary) :
    (perform xs b).getLast? = some (.close .slowFree) ↔ b = some .slowFree := by
  cases b with
  | some b => simp [perform]
  | none =>
    simp only [perform, Option.toList_none, List.map_nil, List.append_nil, List.getLast?_map]
    cases (expand xs).getLast? <;> simp

theorem ends_iff (xs : Sections) (ts : List ℕ) (b : Option Boundary) (t : ℕ) :
    ends (perform (xs ++ [(.meshrep,ts)]) b) t ↔
      b = some .slowFree ∧ ts.getLast? = some t := by
  rw [ends, boundary_iff, recover, final_piece]

theorem full_ending (cycle : Muqam → ℕ) (xs : Sections) (h : (muqamForm cycle).complete xs)
    (b : Option Boundary) :
    headers ((perform xs b).filterMap project) = [.chong,.dastan,.meshrep] ∧
      ((∃ t, (muqamForm cycle).allowed .meshrep t ∧ ends (perform xs b) t) ↔
        b = some .slowFree) := by
  obtain ⟨hs, t, ht, he⟩ := (muqamForm cycle).finish h
  rw [recover]
  refine ⟨hs, ?_⟩
  simp only [ends, boundary_iff, recover]
  exact ⟨fun ⟨_, _, hb, _⟩ ↦ hb, fun hb ↦ ⟨t, ht, hb, he⟩⟩

theorem ending_exists (xs : Sections) (ts : List ℕ) (b : Option Boundary) :
    (∃ t, ends (perform (xs ++ [(.meshrep,ts)]) b) t) ↔ b = some .slowFree ∧ ts ≠ [] := by
  simp only [ends_iff]
  constructor
  · rintro ⟨t, hb, ht⟩
    exact ⟨hb, by intro e; simp [e] at ht⟩
  · rintro ⟨hb, ht⟩
    exact ⟨ts.getLast ht, hb, List.getLast?_eq_getLast_of_ne_nil ht⟩

theorem metered_return (extra bars : ℕ) (xs : Sections) (ts : List ℕ) :
    (returnGroup extra bars).getLast? = some (.bozguy,bars) ∧
    ¬ ∃ t, ends (perform (xs ++ [(.meshrep,ts)]) (some (.metered bars))) t := by
  exact ⟨(return_group extra bars).1, by simp [ending_exists]⟩

def counts (a d m : ℕ) := 10 ≤ a ∧ a ≤ 15 ∧ 3 ≤ d ∧ d ≤ 10 ∧ 1 ≤ m ∧ m ≤ 3

theorem totals (n : ℕ) : (∃ a d m, counts a d m ∧ a + d + m = n) ↔ 14 ≤ n ∧ n ≤ 28 := by
  constructor
  · rintro ⟨a, d, m, h, rfl⟩
    unfold counts at h
    omega
  · intro h
    let a := min 15 (n - 4)
    let d := min 10 (n - a - 1)
    refine ⟨a,d,n-a-d,?_⟩
    unfold counts d a
    omega

theorem extra_tracks (cycle : Muqam → ℕ) (a d m e : ℕ) (h : counts a d m) :
    (muqamForm cycle).lengthOK (a + d + m + e) ↔
      20 - (a + d + m) ≤ e ∧ e ≤ 30 - (a + d + m) := by
  have hn := (totals (a + d + m)).mp ⟨a,d,m,h,rfl⟩
  simp only [muqamForm]
  omega

theorem joint_totals (cycle : Muqam → ℕ) (n : ℕ) :
    ((∃ a d m, counts a d m ∧ a + d + m = n) ∧ (muqamForm cycle).lengthOK n) ↔
    20 ≤ n ∧ n ≤ 28 := by
  rw [totals]
  simp only [muqamForm]
  omega

def byPosition : Muqam → Shash
  | .chong => .instrumental
  | .dastan => .nasrOne
  | .meshrep => .nasrTwo

theorem full_comparison (cycle : Shash → ℕ) (a d m : List ℕ)
    (h : counts a.length d.length m.length) :
    (muqamForm (cycle ∘ byPosition)).complete [(.chong,a),(.dastan,d),(.meshrep,m)] ↔
      (shashForm cycle).complete [(.instrumental,a),(.nasrOne,d),(.nasrTwo,m)] ∧
      20 ≤ a.length + d.length + m.length := by
  have hn := (totals _).mp ⟨_,_,_,h,rfl⟩
  have hi : a.length + (d.length + m.length) ≤ 30 := by omega
  simp [Suite.complete, muqamForm, shashForm, byPosition, add_assoc, hi]

theorem full_separation (n : ℕ) (hn : 0 < n) :
    counts 10 3 1 ∧
    (shashForm (fun _ ↦ n)).complete
      [(.instrumental,List.replicate 10 n),(.nasrOne,List.replicate 3 n),(.nasrTwo,[n])] ∧
    ¬ (muqamForm (fun _ ↦ n)).complete
      [(.chong,List.replicate 10 n),(.dastan,List.replicate 3 n),(.meshrep,[n])] := by
  simp [counts, Suite.complete, shashForm, muqamForm, fitsCycle, hn]

end Musiclib.Syntax.Traditions.Muqam2018
