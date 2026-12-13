import Syntax.Alignment
import Syntax.Instruments.Ensemble
import Syntax.Polyphony.Windows

namespace Musiclib.Syntax.Instruments
open Musiclib.Core Musiclib.Syntax.Polyphony.JointChoice.Windows

private theorem fields {e : TimedEvent} {i : ℕ} {a : Note}
    (h : e.pitch.map (fun p ↦ Note.mk i e.index p e.start e.stop) = some a) :
    a.voice = i ∧ a.index = e.index := by
  cases he : e.pitch with
  | none => simp [he] at h
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst a
    exact ⟨rfl, rfl⟩

theorem line_nodup (i : ℕ) (v : Voice) : (line i v).Nodup := by
  unfold line List.Nodup
  apply List.pairwise_filterMap.mpr
  apply (Alignment.ordered v).imp
  intro e f h a ha b hb he
  have eq := (fields ha).2.symm.trans ((congrArg Note.index he).trans (fields hb).2)
  exact h.2.ne eq

theorem line_voice {i : ℕ} {v : Voice} {a : Note} (h : a ∈ line i v) : a.voice = i := by
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp h
  exact (fields he).1

theorem notes_nodup (score : Score) : (notes score).Nodup := by
  have aux (vs : List Voice) (i : ℕ) :
      let ns := (vs.zipIdx i).flatMap fun v ↦ line v.2 v.1
      ns.Nodup ∧ ∀ a ∈ ns, i ≤ a.voice := by
    induction vs generalizing i with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨hd, hb⟩ := ih (i + 1)
      simp only [List.zipIdx_cons, List.flatMap_cons, List.nodup_append, List.forall_mem_append]
      refine ⟨⟨line_nodup i v, hd, ?_⟩, ?_, ?_⟩
      · rintro a ha b h rfl
        have h₁ := line_voice ha
        have h₂ := hb _ h
        omega
      · exact fun _ h ↦ (line_voice h).symm.le
      · exact fun a h ↦ Nat.le_of_succ_le (hb a h)
  exact (aux score.voices 0).1

structure Machine (A S : Type) where
  valid : Note → S → A → Prop
  advance : Note → S → A → S

namespace Machine

variable {A S T : Type} (m : Machine A S)

def Plays (p : Note → A) : S → List Note → Prop
  | _, [] => True
  | s, n :: ns => m.valid n s (p n) ∧ Plays p (m.advance n s (p n)) ns

noncomputable def edge (n : Note) : Rule (S × List A) := by
  classical
  exact fun x y ↦ decide (∃ a, m.valid n x.1 a ∧ y = (m.advance n x.1 a, x.2 ++ [a]))

theorem edge_iff (n : Note) (s : S) (acc : List A) (y : S × List A) :
    m.edge n (s, acc) y = true ↔ ∃ a, m.valid n s a ∧ y = (m.advance n s a, acc ++ [a]) := by
  simp only [edge, decide_eq_true_eq]

theorem plays_congr {p q : Note → A} {ns : List Note} (h : ns.map p = ns.map q) (s : S) :
    m.Plays p s ns ↔ m.Plays q s ns := by
  induction ns generalizing s with
  | nil => simp [Plays]
  | cons n ns ih =>
    obtain ⟨ha, ht⟩ := List.cons.inj h
    simp only [Plays, ha, ih ht]

theorem trace_iff [Nonempty A] {ns : List Note} (hn : ns.Nodup) (s : S) (acc out : List A) :
    (∃ t, Walk (ns.map m.edge) (s, acc) (t, out)) ↔
      ∃ p, m.Plays p s ns ∧ acc ++ ns.map p = out := by
  induction ns generalizing s acc with
  | nil =>
    obtain ⟨a⟩ := ‹Nonempty A›
    simp only [List.map_nil, Walk, Prod.mk.injEq, Plays, List.append_nil]
    exact ⟨fun ⟨_, _, h⟩ ↦ ⟨fun _ ↦ a, trivial, h⟩, fun ⟨_, _, h⟩ ↦ ⟨s, rfl, h⟩⟩
  | cons n ns ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, Walk, edge_iff, Plays]
    constructor
    · rintro ⟨t, y, ⟨a, ha, rfl⟩, hw⟩
      obtain ⟨p, hp, he⟩ := (ih distinct _ _).mp ⟨t, hw⟩
      let q := fun k : Note ↦ if k = n then a else p k
      have head : q n = a := by simp [q]
      have tail : ns.map q = ns.map p := by
        apply List.map_inj_left.mpr
        intro k hk
        have hkn : k ≠ n := fun e ↦ fresh (e ▸ hk)
        simp [q, hkn]
      refine ⟨q, ?_⟩
      rw [head, tail, m.plays_congr tail]
      exact ⟨⟨ha, hp⟩, by simpa using he⟩
    · rintro ⟨p, ⟨ha, hp⟩, he⟩
      obtain ⟨t, ht⟩ := (ih distinct (m.advance n s (p n)) (acc ++ [p n])).mpr
        ⟨p, hp, by simpa using he⟩
      exact ⟨t, _, ⟨p n, ha, rfl⟩, ht⟩

def Complete (s : S) (ns : List Note) (accept : List A → Prop) :=
  ∃ t out, Walk (ns.map m.edge) (s, []) (t, out) ∧ accept out

theorem complete_iff [Nonempty A] {ns : List Note} (hn : ns.Nodup) (s : S)
    (accept : List A → Prop) : m.Complete s ns accept ↔
      ∃ p, m.Plays p s ns ∧ accept (ns.map p) := by
  constructor
  · rintro ⟨t, out, hw, ha⟩
    obtain ⟨p, hp, he⟩ := (m.trace_iff hn s [] out).mp ⟨t, hw⟩
    rw [List.nil_append] at he
    exact ⟨p, hp, he.symm ▸ ha⟩
  · rintro ⟨p, hp, ha⟩
    obtain ⟨t, ht⟩ := (m.trace_iff hn s [] (ns.map p)).mpr ⟨p, hp, rfl⟩
    exact ⟨t, _, ht, ha⟩

def both (k : Machine A T) : Machine A (S × T) where
  valid n s a := m.valid n s.1 a ∧ k.valid n s.2 a
  advance n s a := (m.advance n s.1 a, k.advance n s.2 a)

theorem both_iff (k : Machine A T) (p : Note → A) (s : S) (t : T) (ns : List Note) :
    (m.both k).Plays p (s, t) ns ↔ m.Plays p s ns ∧ k.Plays p t ns := by
  induction ns generalizing s t with
  | nil => simp [Plays]
  | cons n ns ih =>
    simp only [Plays]
    change (m.valid n s (p n) ∧ k.valid n t (p n)) ∧
      (m.both k).Plays p (m.advance n s (p n), k.advance n t (p n)) ns ↔ _
    rw [ih]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ ↦ ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ ↦ ⟨⟨a, b⟩, c, d⟩⟩

def blocks (test : Note → A → Prop) (items : Note → A → List T) (R : T → T → Prop) :
    Machine A (List T) where
  valid n past a := test n a ∧ (past ++ items n a).Pairwise R
  advance n past a := past ++ items n a

theorem blocks_iff (test : Note → A → Prop) (items : Note → A → List T) (R : T → T → Prop)
    (p : Note → A) (ns : List Note) :
    (blocks test items R).Plays p [] ns ↔ (∀ n ∈ ns, test n (p n)) ∧
      (ns.flatMap fun n ↦ items n (p n)).Pairwise R := by
  suffices ∀ past : List T, past.Pairwise R →
      ((blocks test items R).Plays p past ns ↔ (∀ n ∈ ns, test n (p n)) ∧
        (past ++ ns.flatMap fun n ↦ items n (p n)).Pairwise R) from this [] .nil
  induction ns with
  | nil => intro past h; simp [Plays, h]
  | cons n ns ih =>
    intro past _
    rw [Plays, List.forall_mem_cons, List.flatMap_cons, ← List.append_assoc]
    let chunk := past ++ items n (p n)
    change (test n (p n) ∧ chunk.Pairwise R) ∧ (blocks test items R).Plays p chunk ns ↔ _
    by_cases h : chunk.Pairwise R
    · rw [ih chunk h]
      simp only [h, and_true, and_assoc]
      rfl
    · exact ⟨fun hp ↦ (h hp.1.2).elim, fun hp ↦ (h (List.pairwise_append.mp hp.2).1).elim⟩

theorem single_iff (test : Note → A → Prop) (R : (Note × A) → (Note × A) → Prop)
    (p : Note → A) (ns : List Note) :
    (blocks test (fun n a ↦ [(n, a)]) R).Plays p [] ns ↔
      (∀ n ∈ ns, test n (p n)) ∧ ns.Pairwise (fun n k ↦ R (n, p n) (k, p k)) := by
  have he : (ns.flatMap fun n ↦ [(n, p n)]) = ns.map fun n ↦ (n, p n) := by
    induction ns <;> simp [*]
  rw [blocks_iff, he, List.pairwise_map]

end Machine
end Musiclib.Syntax.Instruments
