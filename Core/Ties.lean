import Core.Sounding
import Mathlib.Logic.Relation

namespace Musiclib.Core.Ties
open Sounding

abbrev Length := PositiveDuration

def join (d e : Length) : Length := ⟨d.val + e.val, add_pos d.property e.property⟩

def total (d : Length) (ds : List Length) : Length :=
  ⟨d.val + (ds.map Subtype.val).sum, add_pos_of_pos_of_nonneg d.property zero_le⟩

inductive Link : List Length → List Length → Prop
  | first (d e : Length) (ds : List Length) : Link (d :: e :: ds) (join d e :: ds)
  | later (d : Length) {xs ys} (h : Link xs ys) : Link (d :: xs) (d :: ys)

theorem Link.count {xs ys} (h : Link xs ys) : xs.length = ys.length + 1 := by
  induction h <;> simp_all

theorem Link.sum {xs ys} (h : Link xs ys) :
    (xs.map Subtype.val).sum = (ys.map Subtype.val).sum := by
  induction h with
  | first => simp [join, add_assoc]
  | later _ _ ih => simp only [List.map_cons, List.sum_cons, ih]

inductive Block where
  | rest (d : Length)
  | chain (p : SpelledPitch) (d : Length) (ds : List Length)

def Block.edges : Block → ℕ
  | .rest _ => 0
  | .chain _ _ ds => ds.length

def Block.collapse : Block → Block
  | .rest d => .rest d
  | .chain p d ds => .chain p (total d ds) []

def Block.written : Block → List Event
  | .rest d => [.rest d.val]
  | .chain p d ds => (d :: ds).map fun e ↦ .note p e.val

inductive Merge : List Block → List Block → Prop
  | here (p : SpelledPitch) {d e : Length} {xs ys : List Length} (zs : List Block)
      (h : Link (d :: xs) (e :: ys)) : Merge (.chain p d xs :: zs) (.chain p e ys :: zs)
  | later (x : Block) {xs ys} (h : Merge xs ys) : Merge (x :: xs) (x :: ys)

def edges (xs : List Block) := (xs.map Block.edges).sum

def normalize (xs : List Block) := xs.map Block.collapse

variable {xs ys : List Block}

theorem Merge.count (h : Merge xs ys) : edges xs = edges ys + 1 := by
  induction h with
  | here _ _ step =>
    have eq := step.count
    simp only [List.length_cons] at eq
    simp only [edges, List.map_cons, List.sum_cons, Block.edges]
    omega
  | later _ _ ih => simp [edges] at ih ⊢; omega

theorem Merge.invariant (h : Merge xs ys) : normalize xs = normalize ys := by
  induction h with
  | @here p d e ds es zs step =>
    have eq : total d ds = total e es := by
      apply Subtype.ext
      simpa [total] using step.sum
    simp [normalize, Block.collapse, eq]
  | later _ _ ih => simp [normalize] at ih ⊢; exact ih

theorem terminating : WellFounded (fun ys xs ↦ Merge xs ys) := by
  apply Subrelation.wf _ (measure edges).wf
  intro ys xs h
  exact Nat.lt_of_succ_le h.count.ge

abbrev Normal (xs : List Block) := ∀ ys, ¬ Merge xs ys

theorem fixed (h : Normal xs) : normalize xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun ys step ↦ h _ (.later x step))
    change x.collapse :: normalize xs = x :: xs
    rw [tail]
    cases x with
    | rest => rfl
    | chain p d ds =>
      cases ds with
      | nil => simp [Block.collapse, total]
      | cons e es => exact (h _ (.here p xs (.first d e es))).elim

theorem normal_form (xs : List Block) :
    Relation.ReflTransGen Merge xs (normalize xs) ∧ Normal (normalize xs) := by
  induction xs using terminating.induction with
  | h xs ih =>
    by_cases step : ∃ ys, Merge xs ys
    · obtain ⟨ys, m⟩ := step
      rw [m.invariant]
      exact ⟨(ih ys m).1.head m, (ih ys m).2⟩
    have done : Normal xs := fun ys h ↦ step ⟨ys, h⟩
    rw [fixed done]
    exact ⟨.refl, done⟩

theorem unique_normal (path : Relation.ReflTransGen Merge xs ys) (done : Normal ys) :
    ys = normalize xs := by
  have eq : normalize xs = normalize ys := by
    clear done
    induction path with
    | refl => rfl
    | tail _ h ih => exact ih.trans h.invariant
  exact (eq.trans (fixed done)).symm

def Sounds (p : SpelledPitch) (t start : Duration) (es : List Event) :=
  ∃ n ∈ events start es, n.pitch = p ∧ n.onset ≤ t ∧ t < n.onset + n.length

def Attacks (p : SpelledPitch) (t start : Duration) (es : List Event) :=
  ∃ n ∈ events start es, n.pitch = p ∧ n.onset = t

theorem sounds_append (p : SpelledPitch) (t start : Duration) (a b : List Event) :
    Sounds p t start (a ++ b) ↔ Sounds p t start a ∨ Sounds p t (start + Voice.elapsed a) b := by
  simp only [Sounds, events_append, Multiset.mem_add, or_and_right, exists_or]

theorem chain_sound (p q : SpelledPitch) (t start : Duration) (ds : List Length) :
    Sounds p t start (ds.map fun e ↦ .note q e.val) ↔
      q = p ∧ start ≤ t ∧ t < start + (ds.map Subtype.val).sum := by
  induction ds generalizing start with
  | nil =>
    apply iff_of_false (by simp [Sounds, events])
    rintro ⟨_, lo, hi⟩
    exact lo.not_gt (by simpa using hi)
  | cons d ds ih =>
    rw [List.map_cons, ← List.singleton_append, sounds_append, ih]
    have single : Sounds p t start [.note q d.val] ↔
        q = p ∧ start ≤ t ∧ t < start + d.val := by simp [Sounds, events]
    rw [single]
    simp only [Voice.elapsed, List.map_cons, List.map_nil, Event.duration, List.sum_cons,
      List.sum_nil, add_zero, ← add_assoc]
    have le : start ≤ start + d.val := le_add_of_nonneg_right zero_le
    have bound : start + d.val ≤ start + d.val + (ds.map Subtype.val).sum :=
      le_add_of_nonneg_right zero_le
    constructor
    · rintro (⟨eq, lo, hi⟩ | ⟨eq, lo, hi⟩)
      · exact ⟨eq, lo, hi.trans_le bound⟩
      · exact ⟨eq, le.trans lo, hi⟩
    rintro ⟨eq, lo, hi⟩
    rcases lt_or_ge t (start + d.val) with h | h
    · exact Or.inl ⟨eq, lo, h⟩
    · exact Or.inr ⟨eq, h, hi⟩

theorem Block.elapsed (b : Block) : Voice.elapsed b.collapse.written = Voice.elapsed b.written := by
  cases b with
  | rest => rfl
  | chain => simp [Voice.elapsed, collapse, written, total, Function.comp_def, Event.duration]

theorem Block.sounds (b : Block) (p : SpelledPitch) (t start : Duration) :
    Sounds p t start b.collapse.written ↔ Sounds p t start b.written := by
  cases b with
  | rest => rfl
  | chain q d ds =>
    rw [collapse, written, written, chain_sound, chain_sound]
    simp [total]

theorem sound_preserved (xs : List Block) (p : SpelledPitch) (t start : Duration) :
    Sounds p t start ((normalize xs).flatMap Block.written) ↔
    Sounds p t start (xs.flatMap Block.written) := by
  induction xs generalizing start with
  | nil => rfl
  | cons b xs ih =>
    simp only [normalize, List.map_cons, List.flatMap_cons, sounds_append, Block.elapsed,
      Block.sounds] at ih ⊢
    rw [ih]

theorem reattack (p : SpelledPitch) (d e : Length) :
    (∀ t, Sounds p t 0 [.note p d.val, .note p e.val] ↔
      Sounds p t 0 [.note p (d.val + e.val)]) ∧
    Attacks p d.val 0 [.note p d.val, .note p e.val] ∧
    ¬ Attacks p d.val 0 [.note p (d.val + e.val)] ∧
    events 0 [.note p d.val, .note p e.val] ≠ events 0 [.note p (d.val + e.val)] := by
  have a : Attacks p d.val 0 [.note p d.val, .note p e.val] := by
    exact ⟨⟨d.val, e.val, p⟩, by simp [events], rfl, rfl⟩
  have b : ¬ Attacks p d.val 0 [.note p (d.val + e.val)] := by
    rintro ⟨n, hn, _, ht⟩
    have eq : n = ⟨0, d.val + e.val, p⟩ := by simpa [events] using hn
    subst n
    exact d.2.ne ht
  refine ⟨fun t ↦ ?_, a, b, fun h ↦ b ?_⟩
  · simpa [Block.collapse, Block.written, total] using
      (Block.sounds (.chain p d [e]) p t 0).symm
  · unfold Attacks at a ⊢
    rw [← h]
    exact a

theorem middle_c :
    let c : SpelledPitch := ⟨.C, 0, 4⟩
    let beat : Length := ⟨1, by decide⟩
    let voice := [Block.chain c beat [beat], .chain c beat [], .rest beat, .chain c beat []]
    (normalize voice).flatMap Block.written = [.note c 2, .note c 1, .rest 1, .note c 1] ∧
      ¬ Attacks c 1 0 [.note c 2] := by
  dsimp only
  exact ⟨by decide +kernel, by simp [Attacks, events]⟩

end Musiclib.Core.Ties
