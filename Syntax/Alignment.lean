import Syntax.RuleSet
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Syntax.Alignment
open Musiclib.Core

abbrev Ordered (xs : List TimedEvent) :=
  xs.Pairwise (fun x y ↦ x.stop ≤ y.start ∧ x.index < y.index)

private theorem scan_bound (es : List Event) (i : ℕ) (t : Duration) :
    ∀ x ∈ timeline.scan i t es, t ≤ x.start ∧ i ≤ x.index := by
  induction es generalizing i t with
  | nil => simp [timeline.scan]
  | cons e es ih =>
    rw [timeline.scan, List.forall_mem_cons]
    refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
    intro x hx
    obtain ⟨hs, hi⟩ := ih _ _ x hx
    exact ⟨(le_add_of_nonneg_right zero_le).trans hs, Nat.le_of_succ_le hi⟩

theorem ordered (v : Voice) : Ordered (timeline v) := by
  suffices ∀ (es : List Event) (i : ℕ) (t : Duration), Ordered (timeline.scan i t es) from
    this v.events 0 0
  intro es
  induction es with
  | nil => simp [Ordered, timeline.scan]
  | cons e es ih =>
    intro i t
    rw [timeline.scan, Ordered, List.pairwise_cons]
    exact ⟨scan_bound es (i + 1) (t + e.duration), ih _ _⟩

def cut (a b : TimedEvent) : Slice := ⟨a, b, max a.start b.start, min a.stop b.stop⟩

def indices (s : Slice) := (s.cf.index, s.cp.index)

def Intersects (xs ys : List TimedEvent) (s : Slice) :=
  s.cf ∈ xs ∧ s.cp ∈ ys ∧ s = cut s.cf s.cp ∧ s.start < s.stop

private def advance (a b : TimedEvent) (xs : List TimedEvent) :=
  if a.stop ≤ b.stop then xs else a :: xs

private theorem step (a b : TimedEvent) (xs ys : List TimedEvent) :
    align (a :: xs) (b :: ys) =
      let tail := align (advance a b xs) (advance b a ys)
      if (cut a b).start < (cut a b).stop then cut a b :: tail else tail := by
  rcases lt_trichotomy a.stop b.stop with h | h | h
  · simp [align, advance, cut, h, h.le, h.not_ge]
  · simp [align, advance, cut, h]
  · simp [align, advance, cut, h, h.le, h.not_ge, h.not_gt]

private theorem ordered_tail {a : TimedEvent} {xs : List TimedEvent} (h : Ordered (a :: xs))
    (b : TimedEvent) : Ordered (advance a b xs) := by
  unfold advance
  split
  · exact (List.pairwise_cons.mp h).2
  · exact h

private theorem tail_mem {a b x : TimedEvent} {xs : List TimedEvent}
    (h : x ∈ advance a b xs) : x ∈ a :: xs := by
  unfold advance at h
  split at h
  · exact List.mem_cons_of_mem _ h
  · exact h

private theorem retained {a b x y : TimedEvent} {xs ys : List TimedEvent}
    (hy : Ordered (b :: ys)) (hx : x ∈ a :: xs) (hm : y ∈ b :: ys)
    (ov : y.start < x.stop) (diff : x = a → y ≠ b) : x ∈ advance a b xs := by
  unfold advance
  split
  next h =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have le := ((List.pairwise_cons.mp hy).1 y
        ((List.mem_cons.mp hm).resolve_left (diff rfl))).1
      exact False.elim (ov.not_ge (h.trans le))
    · exact hx
  · exact hx

private theorem split_pair {a b : TimedEvent} {xs ys : List TimedEvent}
    (ha : Ordered (a :: xs)) (hb : Ordered (b :: ys)) (s : Slice) :
    Intersects (a :: xs) (b :: ys) s ↔
      (s = cut a b ∧ (cut a b).start < (cut a b).stop) ∨
      Intersects (advance a b xs) (advance b a ys) s := by
  constructor
  · rintro ⟨hx, hy, eq, pos⟩
    by_cases both : s.cf = a ∧ s.cp = b
    · have same := eq.trans (congrArg₂ cut both.1 both.2)
      exact Or.inl ⟨same, same ▸ pos⟩
    have ov : max s.cf.start s.cp.start < min s.cf.stop s.cp.stop := by
      rw [congrArg Slice.start eq, congrArg Slice.stop eq] at pos
      exact pos
    right
    exact ⟨retained hb hx hy ((le_max_right ..).trans_lt (ov.trans_le (min_le_left ..)))
      (fun h k ↦ both ⟨h, k⟩),
      retained ha hy hx ((le_max_left ..).trans_lt (ov.trans_le (min_le_right ..)))
      (fun h k ↦ both ⟨k, h⟩), eq, pos⟩
  · rintro (⟨rfl, pos⟩ | ⟨hx, hy, eq, pos⟩)
    · exact ⟨List.mem_cons_self, List.mem_cons_self, rfl, pos⟩
    · exact ⟨tail_mem hx, tail_mem hy, eq, pos⟩

private theorem strict_tail {a b x : TimedEvent} {xs : List TimedEvent}
    (ha : Ordered (a :: xs)) (le : a.stop ≤ b.stop) (hx : x ∈ advance a b xs) :
    a.index < x.index := by
  rw [advance, ite_eq_left le] at hx
  exact ((List.pairwise_cons.mp ha).1 _ hx).2

private theorem sweep (xs ys : List TimedEvent) (hx : Ordered xs) (hy : Ordered ys) :
    (∀ s, s ∈ align xs ys ↔ Intersects xs ys s) ∧ ((align xs ys).map indices).Nodup := by
  match xs, ys with
  | [], ys => simp [align, Intersects]
  | a :: xs, [] => simp [align, Intersects]
  | a :: xs, b :: ys =>
    obtain ⟨mem, nodup⟩ := sweep (advance a b xs) (advance b a ys)
      (ordered_tail hx b) (ordered_tail hy a)
    rw [step]
    dsimp only
    split
    next h =>
      constructor
      · intro s
        rw [List.mem_cons, mem, split_pair hx hy]
        simp only [h, and_true]
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, nodup⟩
        intro hit
        obtain ⟨s, hs, eq⟩ := List.mem_map.mp hit
        have e := (mem s).mp hs
        rcases le_total a.stop b.stop with le | le
        · exact (strict_tail hx le e.1).ne' (congrArg Prod.fst eq)
        · exact (strict_tail hy le e.2.1).ne' (congrArg Prod.snd eq)
    next h =>
      refine ⟨?_, nodup⟩
      intro s
      rw [mem, split_pair hx hy]
      simp only [h, and_false, false_or]
termination_by xs.length + ys.length
decreasing_by
  have total := le_total a.stop b.stop
  unfold advance
  split_ifs <;> simp only [List.length_cons] <;> first | omega | cases total <;> contradiction

theorem mem_align (a b : Voice) (s : Slice) :
    s ∈ align (timeline a) (timeline b) ↔ Intersects (timeline a) (timeline b) s :=
  (sweep _ _ (ordered a) (ordered b)).1 s

theorem pairs_nodup (a b : Voice) :
    ((align (timeline a) (timeline b)).map indices).Nodup :=
  (sweep _ _ (ordered a) (ordered b)).2

theorem sweep_examples :
    let a : Voice := ⟨[.rest 0, .rest 1, .note ⟨.C, 0, 4⟩ 2]⟩
    let b : Voice := ⟨[.note ⟨.G, 0, 3⟩ 1, .rest 1]⟩
    (align (timeline a) (timeline b)).map indices = [(1, 0), (2, 1)] ∧
    align (timeline a) (timeline ⟨[]⟩) = [] := by decide +kernel

end Musiclib.Syntax.Alignment
