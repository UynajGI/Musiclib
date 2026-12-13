import Syntax.Phrase.Edit
import Syntax.Phrase.Stabilizer

namespace Musiclib.Syntax.Phrase
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Syntax.Polyphony

namespace Motive

theorem source_follow (g h : Transform) {n i : ℕ} (hi : i < n) :
    source (follow g h).backward n i = source g.backward n (source h.backward n i) := by
  cases eg : g.backward <;> cases eh : h.backward <;> simp [source, follow, eg, eh]
  omega

def unitRate (g : Transform) : Transform := { g with rate := 1, positive := by decide }

private theorem zero_lengths {s : Subject} (h : elapsed s = 0) : ∀ a ∈ s, a.2 = 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have e : elapsed (a :: s) = a.2 + elapsed s := by
      simp [elapsed, realize, Voice.elapsed, Event.duration]
    rw [e, add_eq_zero_iff_of_nonneg zero_le zero_le] at h
    simpa using And.intro h.1 (ih h.2)

theorem rescale_zero (g : Transform) {s : Subject} (h : elapsed s = 0) :
    act (unitRate g) s = act g s := by
  unfold act
  apply List.map_inj_left.mpr
  intro a ha
  have hm : a ∈ s := by unfold order at ha; split at ha <;> simpa using ha
  simp [atNote, unitRate, zero_lengths h a hm]

private theorem forced_unit (g : Transform) (x : Tone) (s : Subject)
    (eq : act g (x :: s) = x :: s) : candidate x s (g.backward, g.reflected) = unitRate g := by
  let y := (x :: s)[source g.backward (x :: s).length 0]'(valid_source _ (by simp))
  have h0 := congrArg (fun l : Subject ↦ l[0]?) eq
  have hlen : 0 < (act g (x :: s)).length := by simp [size]
  change (act g (x :: s))[0]? = some x at h0
  rw [List.getElem?_eq_getElem hlen, position g (x :: s) 0 (by simp)] at h0
  have first := congrArg Prod.fst (Option.some.inj h0).symm
  change x.1 = g.shift.applyTo (mirror g.reflected y.1) at first
  have hi : Interval.between (mirror g.reflected y.1) x.1 = g.shift := by
    rw [first, Interval.between_applyTo]
  change (⟨g.backward, g.reflected, Interval.between (mirror g.reflected y.1) x.1, 1,
    by decide⟩ : Transform) = unitRate g
  rw [hi]
  rfl

theorem fixes_iff (g : Transform) (x : Tone) (s : Subject) :
    act g (x :: s) = x :: s ↔ unitRate g ∈ stabilizer x s ∧
      (elapsed (x :: s) = 0 ∨ g.rate = 1) := by
  have unit (hr : g.rate = 1) : unitRate g = g := by
    cases g
    simp_all [unitRate]
  rw [stabilizer, Finset.mem_filter]
  constructor
  · intro he
    have h : elapsed (x :: s) = 0 ∨ g.rate = 1 := by
      rcases (show 0 ≤ elapsed (x :: s) from zero_le).eq_or_lt with hz | hp
      · exact .inl hz.symm
      · exact .inr (fixed_rate _ _ hp he)
    refine ⟨⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, forced_unit _ _ _ he⟩, ?_⟩, h⟩
    rcases h with hz | hr
    · exact (rescale_zero g hz).trans he
    · rwa [unit hr]
  · rintro ⟨⟨_, he⟩, hz | hr⟩
    · exact (rescale_zero g hz).symm.trans he
    · rwa [unit hr] at he

end Motive

namespace Edit

private theorem erased (p : List Step) (j : ℕ) :
    origin (.erase :: p) j = (origin p j).map Nat.succ := by
  simp [origin, link, advance, Function.comp_def]

private theorem kept (p : List Step) (j : ℕ) :
    origin (.keep :: p) (j + 1) = (origin p j).map Nat.succ := by
  simp [origin, link, advance, Function.comp_def]

private theorem pre_keep (p : List Step) (n j : ℕ) (h : j < n) :
    origin (List.replicate n .keep ++ p) j = some j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases j with
    | zero => rfl
    | succ j => rw [kept, ih _ (by omega)]; rfl

private theorem post_keep (p : List Step) (n j : ℕ) :
    origin (List.replicate n .keep ++ p) (n + j) = (origin p j).map (n + ·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Nat.succ_add, kept, ih]
    simp [Function.comp_def, Nat.succ_add]

private theorem post_insert (p : List Step) (n j : ℕ) :
    origin (List.replicate n .insert ++ p) (n + j) = origin p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Nat.succ_add]
    exact ih

private theorem pre_insert (p : List Step) (n j : ℕ) (h : j < n) :
    origin (List.replicate n .insert ++ p) j = none := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases j with
    | zero => rfl
    | succ j => exact ih _ (by omega)

theorem truncate_position (a b c j : ℕ) (h : j < b) :
    origin (List.replicate a .erase ++ List.replicate b .keep ++ List.replicate c .erase) j =
      some (a + j) := by
  induction a with
  | zero => simpa using pre_keep (List.replicate c .erase) b j h
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, erased, ih, Nat.succ_add]
    rfl

theorem expand_position (a b c j : ℕ) :
    let p := List.replicate a .insert ++ List.replicate b .keep ++ List.replicate c .insert
    (j < a → origin p j = none) ∧ (j < b → origin p (a + j) = some j) ∧
    (j < c → origin p (a + (b + j)) = none) := by
  dsimp only
  rw [List.append_assoc, post_insert, post_insert, post_keep]
  refine ⟨pre_insert _ a j, pre_keep _ b j, fun hj ↦ ?_⟩
  have h : origin (List.replicate c .insert) j = none := by simpa using pre_insert [] c j hj
  rw [h]; rfl

theorem insert_position (a b c j : ℕ) :
    let p := List.replicate a .keep ++ List.replicate b .insert ++ List.replicate c .keep
    (j < a → origin p j = some j) ∧ (j < b → origin p (a + j) = none) ∧
    (j < c → origin p (a + (b + j)) = some (a + j)) := by
  dsimp only
  rw [List.append_assoc, post_keep, post_keep, post_insert]
  refine ⟨pre_keep _ a j, fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [pre_insert _ _ _ hj]; rfl
  · have h : origin (List.replicate c .keep) j = some j := by simpa using pre_keep [] c j hj
    rw [h]; rfl

theorem Aligned.retained {α : Type} [DecidableEq α] {xs ys : List α} {p : List Step}
    (h : Aligned xs ys p) (hk : cost p < xs.length) : ∃ x ∈ xs, x ∈ ys := by
  induction h with
  | done => simp at hk
  | both x y _ ih =>
    by_cases eq : x = y
    · exact ⟨x, by simp, by simp [eq]⟩
    simp [cost, pair, eq, charge] at hk
    obtain ⟨a, ha, hb⟩ := ih hk
    exact ⟨a, .tail _ ha, .tail _ hb⟩
  | erase x _ ih =>
    simp [cost, charge] at hk
    obtain ⟨a, ha, hb⟩ := ih hk
    exact ⟨a, .tail _ ha, hb⟩
  | insert y _ ih =>
    simp only [cost, charge] at hk
    obtain ⟨a, ha, hb⟩ := ih (by omega)
    exact ⟨a, ha, .tail _ hb⟩

open Motive

private def directions := [(false, false), (false, true), (true, false), (true, true)]

def anchors (x y : Tone) : List Transform :=
  if h : 0 < y.2 / x.2 then
    directions.map fun f ↦
      ⟨f.1, f.2, Interval.between (mirror f.2 x.1) y.1, y.2 / x.2, h⟩
  else []

theorem anchored (g : Transform) (x : Tone) (hx : 0 < x.2) : g ∈ anchors x (atNote g x) := by
  have hr : (atNote g x).2 / x.2 = g.rate := mul_div_cancel_right₀ _ (ne_of_gt hx)
  have hs : Interval.between (mirror g.reflected x.1) (atNote g x).1 = g.shift :=
    Interval.between_applyTo _ _
  rw [anchors, dite_eq_left (by rw [hr]; exact g.positive)]
  have hf : ∀ f : Bool × Bool, f ∈ directions := by decide
  refine List.mem_map.mpr ⟨(g.backward, g.reflected), hf _, ?_⟩
  simp only [hs]
  congr

def transforms (xs ys : Subject) := (xs.flatMap fun x ↦ ys.flatMap (anchors x)).eraseDups

def search (xs ys : Subject) (k : ℕ) :=
  (transforms xs ys).flatMap fun g ↦ (allMatches g xs ys k).map (g, ·)

theorem search_iff (xs ys : Subject) (k : ℕ) (hx : ∀ x ∈ xs, 0 < x.2) (hk : k < xs.length)
    (g : Transform) (a n : ℕ) (p : List Step) :
    (g, a, n, p) ∈ search xs ys k ↔ a + n ≤ ys.length ∧
      Aligned (act g xs) ((ys.drop a).take n) p ∧ cost p ≤ k := by
  simp only [search, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, hm, rfl, rfl⟩
    exact (allMatches_iff _ _ _ _ _ _ _).mp hm
  · rintro ⟨ha, hal, hc⟩
    refine ⟨g, ?_, (a, n, p), (allMatches_iff _ _ _ _ _ _ _).mpr ⟨ha, hal, hc⟩, rfl, rfl⟩
    obtain ⟨y, hym, hw⟩ := hal.retained (by rw [size]; exact hc.trans_lt hk)
    obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hym
    have hxs : x ∈ xs := by unfold order at hm; split at hm <;> simpa using hm
    have hys := List.mem_of_mem_drop (List.mem_of_mem_take hw)
    simp only [transforms, List.mem_eraseDups, List.mem_flatMap]
    exact ⟨x, hxs, _, hys, anchored g x (hx x hxs)⟩

theorem unbounded_rates (xs : Subject) (k : ℕ) (hk : xs.length ≤ k) (g : Transform) :
    (0, 0, List.replicate xs.length .erase) ∈ allMatches g xs [] k := by
  rw [allMatches_iff]
  have h := removeAll (act g xs)
  rw [size] at h
  exact ⟨by simp, h, by simpa [cost_replicate, charge] using hk⟩

end Edit
end Musiclib.Syntax.Phrase
