import Syntax.Traditions.MuqamMetre

namespace Musiclib.Syntax.Traditions.Muqam2018.Transfer
open Musiclib.Syntax.Traditions.RoutesWest

variable {A : Type}

def decode : List (A × Option ℕ) → List ℕ × List (A × List ℕ)
  | [] => ([], [])
  | (s, none) :: rest =>
    let r := decode rest
    ([], (s, r.1) :: r.2)
  | (_, some t) :: rest =>
    let r := decode rest
    (t :: r.1, r.2)

private theorem decode_tracks (s : A) (ts : List ℕ) (ys : List (A × Option ℕ)) :
    decode (ts.map (fun t ↦ (s, some t)) ++ ys) =
      (ts ++ (decode ys).1, (decode ys).2) := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [decode, ih]

theorem decode_expand (xs : List (A × List ℕ)) : decode (expand xs) = ([], xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s, ts⟩ := x
    change decode ((s, none) :: (ts.map (fun t ↦ (s, some t)) ++ expand xs)) = _
    simp [decode, decode_tracks, ih]

def Accepted (s : Suite A) (ys : List (A × Option ℕ)) :=
  let xs := (decode ys).2
  expand xs = ys ∧ headers ys = [s.opening, s.middle, s.closing] ∧
    (∀ x ∈ xs, x.2 ≠ [] ∧ ∀ t ∈ x.2, s.allowed x.1 t) ∧
    s.lengthOK (xs.flatMap Prod.snd).length

theorem accepted_iff (s : Suite A) (ys : List (A × Option ℕ)) :
    Accepted s ys ↔ ∃! xs, s.complete xs ∧ expand xs = ys := by
  constructor
  · rintro ⟨eq, ord, ok⟩
    refine ⟨(decode ys).2, ⟨⟨?_, ok⟩, eq⟩, ?_⟩
    · rw [← ordered, eq, ord]
    rintro xs ⟨_, rfl⟩
    rw [decode_expand]
  rintro ⟨xs, ⟨h, rfl⟩, _⟩
  simp only [Accepted, decode_expand, ordered, true_and]
  exact h

theorem accepted_end (s : Suite A) {ys : List (A × Option ℕ)} (h : Accepted s ys) (t : ℕ) :
    ys.getLast? = some (s.closing, some t) ↔
      ∃ ts, (decode ys).2.getLast? = some (s.closing, ts) ∧ ts.getLast? = some t := by
  obtain ⟨xs, ⟨hx, rfl⟩, _⟩ := (accepted_iff s ys).mp h
  have ord := hx.1
  rcases xs with _ | ⟨⟨x, a⟩, _ | ⟨⟨y, b⟩, _ | ⟨⟨z, c⟩, xs⟩⟩⟩ <;> simp at ord
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ord
  rw [decode_expand]
  simpa using (final_piece [(s.opening, a), (s.middle, b)] s.closing c t)

theorem performed_iff (p : Muqam → ℕ) (xs : Sections) (b : Option Boundary) :
    (Accepted (muqamForm p) ((perform xs b).filterMap project) ∧
      ∃ t, (muqamForm p).allowed .meshrep t ∧ ends (perform xs b) t) ↔
    (muqamForm p).complete xs ∧ b = some .slowFree := by
  have eq : Accepted (muqamForm p) ((perform xs b).filterMap project) ↔
      (muqamForm p).complete xs := by
    simp only [recover, Accepted, decode_expand, ordered, true_and, Suite.complete]
  rw [eq]
  exact and_congr_right fun h ↦ (full_ending p xs h b).2

theorem mislabelled (q : Shash → ℕ) (a b c : ℕ) :
    ¬ Accepted (shashForm q) [(.instrumental, none), (.nasrOne, some a), (.nasrOne, none),
      (.nasrOne, some b), (.nasrTwo, none), (.nasrTwo, some c)] := by
  intro h
  simpa [decode, expand] using h.1

def relabel (f : Muqam → Shash) (xs : Sections) := xs.map fun x ↦ (f x.1, x.2)

abbrev Transfers (p : Muqam → ℕ) (q : Shash → ℕ) (f : Muqam → Shash) :=
  ∀ xs, (muqamForm p).complete xs → (shashForm q).complete (relabel f xs)

def probe (p : Muqam → ℕ) : Sections :=
  [(.chong, List.replicate 10 (p .chong)), (.dastan, List.replicate 9 (p .dastan)),
   (.meshrep, [p .meshrep])]

theorem probe_ok (p : Muqam → ℕ) (hp : ∀ i, 0 < p i) :
    (muqamForm p).complete (probe p) ∧ counts 10 9 1 := by
  refine ⟨⟨rfl, ?_, by change 20 ≤ 20 ∧ 20 ≤ 30; decide⟩, by unfold counts; decide⟩
  intro x hx
  simp only [probe, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [muqamForm, fitsCycle, hp]

theorem probe_iff (p : Muqam → ℕ) (q : Shash → ℕ) (f : Muqam → Shash)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    (shashForm q).complete (relabel f (probe p)) ↔
      f = byPosition ∧ ∀ i, q (f i) ∣ p i := by
  constructor
  · intro h
    have ord : [f .chong, f .dastan, f .meshrep] =
        [Shash.instrumental, .nasrOne, .nasrTwo] := h.1
    simp only [List.cons.injEq] at ord
    constructor
    · funext i
      cases i
      · exact ord.1
      · exact ord.2.1
      · exact ord.2.2.1
    intro i
    have mem : ∃ ts, (i, ts) ∈ probe p ∧ p i ∈ ts := by
      cases i
      · exact ⟨_, List.mem_cons_self, by simp⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          List.mem_cons_self⟩
    obtain ⟨ts, hin, ht⟩ := mem
    have hit : (f i, ts) ∈ relabel f (probe p) := List.mem_map.mpr ⟨(i, ts), hin, rfl⟩
    simpa using ((h.2.1 _ hit).2 _ ht).2.2
  rintro ⟨rfl, hd⟩
  refine ⟨rfl, ?_, trivial⟩
  intro x hx
  obtain ⟨⟨i, ts⟩, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ne, ok⟩ := (probe_ok p hp).1.2.1 _ hi
  exact ⟨ne, fun t ht ↦ ⟨(ok t ht).1, hq _, (hd i).trans (ok t ht).2.2⟩⟩

theorem transfer_iff (p : Muqam → ℕ) (q : Shash → ℕ) (f : Muqam → Shash)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    Transfers p q f ↔ f = byPosition ∧ ∀ i, q (f i) ∣ p i := by
  constructor
  · exact fun h ↦ (probe_iff p q f hp hq).mp (h _ (probe_ok p hp).1)
  rintro ⟨rfl, hd⟩ xs hx
  refine ⟨?_, ?_, trivial⟩
  · have h := congrArg (List.map byPosition) hx.1
    simpa [relabel, List.map_map, Function.comp_def, muqamForm, shashForm, byPosition] using h
  intro x hmem
  obtain ⟨⟨i, ts⟩, hi, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨ne, ok⟩ := hx.2.1 _ hi
  exact ⟨ne, fun t ht ↦ ⟨(ok t ht).1, hq _, (hd i).trans (ok t ht).2.2⟩⟩

theorem no_reverse (p : Muqam → ℕ) (q : Shash → ℕ) (hq : ∀ j, 0 < q j) :
    ∃ xs, (shashForm q).complete (relabel byPosition xs) ∧ ¬ (muqamForm p).complete xs := by
  refine ⟨[(.chong, [q .instrumental]), (.dastan, [q .nasrOne]), (.meshrep, [q .nasrTwo])],
    ?_, fun h ↦ ?_⟩
  · simp [shashForm, Suite.complete, relabel, byPosition, fitsCycle, hq]
  · have lo : 20 ≤ 3 := h.2.2.1
    omega

theorem one_bar_failure (o : Metre.Order) (i : Metre.Entry) (u : Metre.Usul)
    (p : Muqam → ℕ) (q : Shash → ℕ) (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    (a : p .chong = Metre.width o i) (b : q .instrumental = Metre.period u) :
    ¬ (shashForm q).complete (relabel byPosition (probe p)) := by
  intro h
  have dvd : q .instrumental ∣ p .chong := ((probe_iff _ _ _ hp hq).mp h).2 .chong
  rw [a, b] at dvd
  exact (Metre.one_bar o u i).2 ⟨b ▸ hq .instrumental, by simpa using dvd⟩

theorem swapped (p : Muqam → ℕ) (q : Shash → ℕ) (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) :
    ¬ Transfers p q (fun i ↦ match i with
      | .chong => .instrumental | .dastan => .nasrTwo | .meshrep => .nasrOne) := by
  rw [transfer_iff _ _ _ hp hq]
  intro h
  have bad : Shash.nasrTwo = .nasrOne := congrFun h.1 .dastan
  cases bad

end Musiclib.Syntax.Traditions.Muqam2018.Transfer
