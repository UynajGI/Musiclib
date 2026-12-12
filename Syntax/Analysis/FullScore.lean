import Syntax.Analysis.Continuity

namespace Musiclib.Syntax.Analysis.FullScore
open Musiclib.Core

structure Run where
  pitch : Option SpelledPitch
  length : ℕ

structure Cell where
  index : ℕ
  pitch : Option SpelledPitch
  onset : Bool
  deriving DecidableEq

structure Slice where
  soprano : Cell
  alto : Cell
  tenor : Cell
  bass : Cell
  deriving DecidableEq

def expand (xs : List Run) : List Cell :=
  xs.zipIdx.flatMap fun x ↦ (List.range x.1.length).map fun n ↦
    ⟨x.2,x.1.pitch,n == 0⟩

def grid (s a t b : List Run) : List Slice :=
  ((expand s).zip (expand a)).zipWith (fun x y ↦ ⟨x.1,x.2,y.1,y.2⟩)
    ((expand t).zip (expand b))

def change (x : Slice) := x.soprano.onset || x.alto.onset || x.tenor.onset || x.bass.onset

def outer (x : Slice) :=
  (x.soprano.onset && x.soprano.pitch.isSome) || (x.bass.onset && x.bass.pitch.isSome)

def pillars (x : Slice) : Bool :=
  x.soprano.onset && x.bass.onset && x.soprano.pitch.any (fun p ↦ x.bass.pitch.any fun q ↦
    decide (q.chromatic ≤ p.chromatic ∧ (p.chromatic - q.chromatic) % 12 ∈ [0,3,4,7,8,9]))

abbrev Location := ℕ × ℕ × ℕ × ℕ × ℕ

def locate (x : Slice × ℕ) : Location :=
  (x.2,x.1.soprano.index,x.1.alto.index,x.1.tenor.index,x.1.bass.index)

def levels (xs : List Slice) : List Location × List Location × List Location :=
  let front := xs.zipIdx.filter fun x ↦ change x.1
  let middle := front.filter fun x ↦ outer x.1
  (front.map locate,middle.map locate,(middle.filter fun x ↦ pillars x.1).map locate)

theorem nested (xs : List Slice) : (levels xs).2.2.Sublist (levels xs).2.1 ∧
    (levels xs).2.1.Sublist (levels xs).1 := by
  exact ⟨(List.filter_sublist).map locate,(List.filter_sublist).map locate⟩

private def same (a b : List Location) : Bool := decide (a = b)

def check (s a t b : List Run) (ticks : ℕ)
    (certificate : List Location × List Location × List Location) : Bool :=
  decide (0 < ticks) && [s,a,t,b].all (fun v ↦ (expand v).length == ticks &&
    v.all (fun e ↦ decide (0 < e.length))) &&
  !certificate.2.2.isEmpty &&
    (let rows := levels (grid s a t b)
     same rows.1 certificate.1 && same rows.2.1 certificate.2.1 && same rows.2.2 certificate.2.2)

theorem checked_layers {s a t b : List Run} {ticks : ℕ}
    {f m z : List Location} (h : check s a t b ticks (f,m,z) = true) :
    z.Sublist m ∧ m.Sublist f := by
  have hc := (Bool.and_eq_true_iff.mp h).2
  simp only [same,Bool.and_eq_true_iff,decide_eq_true_eq] at hc
  obtain ⟨⟨hf,hm⟩,hz⟩ := hc
  simpa only [hf,hm,hz] using nested (grid s a t b)

private def run (l : Letter) (o : ℤ) (n : ℕ) : Run := ⟨some ⟨l,0,o⟩,n⟩

theorem intervening_alto :
    let s := [run .E 4 2]
    let a := [run .C 4 1,run .B 3 1]
    let t := [run .G 3 2]
    let b := [run .C 3 2]
    let x : Location := (0,0,0,0,0)
    check s a t b 2 ([x,(1,0,1,0,0)],[x],[x]) = true ∧
    check s a t b 2 ([x],[x],[x]) = false := by decide +kernel

namespace R278

private def tone (i : ℕ) (l : Letter) (alter octave : ℤ) (attack : Bool) : Cell :=
  ⟨i,some ⟨l,alter,octave⟩,attack⟩

def first : List Slice :=
  [⟨tone 21 .G 1 4 true,tone 23 .G 1 4 true,tone 23 .B 0 3 true,tone 23 .E 0 3 true⟩,
   ⟨tone 22 .F 1 4 true,tone 25 .E 0 4 true,tone 24 .B 0 3 true,tone 24 .B 0 2 true⟩,
   ⟨tone 22 .F 1 4 false,tone 26 .D 1 4 true,tone 24 .B 0 3 false,tone 24 .B 0 2 false⟩,
   ⟨tone 23 .E 0 4 true,tone 27 .B 0 3 true,tone 26 .G 1 3 true,tone 25 .E 0 3 true⟩]

def second : List Slice :=
  [⟨tone 46 .G 1 4 true,tone 55 .E 0 4 true,tone 53 .B 0 3 true,tone 56 .E 0 3 true⟩,
   ⟨tone 47 .F 1 4 true,tone 56 .E 0 4 true,tone 54 .C 1 4 true,tone 57 .A 1 2 true⟩,
   ⟨tone 47 .F 1 4 false,tone 57 .D 1 4 true,tone 55 .B 0 3 true,tone 58 .B 0 2 true⟩,
   ⟨tone 48 .E 0 4 true,tone 58 .B 0 3 true,tone 57 .G 1 3 true,tone 59 .E 0 3 true⟩]

def beats (xs : List Slice) (scale start : ℕ) :=
  (List.range 4).map fun i ↦ xs[(start + i) * scale]?

def agrees (xs : List Slice) (scale : ℕ) (a b : List Slice) : Bool :=
  decide (0 < scale ∧ beats xs scale 20 = a.map some ∧ beats xs scale 52 = b.map some)

private theorem recover {a b : List Slice} (h : a.map some = b.map some) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq,Option.some.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

theorem unique {xs : List Slice} {scale : ℕ} {a b c d : List Slice}
    (h : agrees xs scale a b = true) (k : agrees xs scale c d = true) : a = c ∧ b = d := by
  unfold agrees at h k
  obtain ⟨_,ha,hb⟩ := of_decide_eq_true h
  obtain ⟨_,hc,hd⟩ := of_decide_eq_true k
  exact ⟨recover (ha.symm.trans hc),recover (hb.symm.trans hd)⟩

def compareCadences (a b : List Slice) : Bool :=
  match a,b with
  | [u,v,w,x],[p,q,r,s] =>
    [u,v,w,x].map (fun z ↦ z.soprano.pitch) == [p,q,r,s].map (fun z ↦ z.soprano.pitch) &&
    [u,w,x].map (fun z ↦ z.bass.pitch) == [p,r,s].map (fun z ↦ z.bass.pitch) &&
    u.alto.pitch != p.alto.pitch && v.bass.pitch != q.bass.pitch &&
    w.soprano.index == v.soprano.index && r.soprano.index == q.soprano.index &&
    w.bass.index == v.bass.index && r.bass.index == q.bass.index + 1 &&
    !w.soprano.onset && !r.soprano.onset && !w.bass.onset && r.bass.onset
  | _,_ => false

theorem different_entries : compareCadences first second = true ∧
    compareCadences first first = false ∧ compareCadences second first = false ∧
    compareCadences first (second.map fun z ↦
      { z with bass := { z.bass with onset := false } }) = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def support (xs : List Slice) : Prop :=
  xs.map (fun s ↦ s.soprano.pitch) =
    (Hierarchy.degrees ⟨⟨.E,0,3⟩,.major⟩ .third).map some ∧
  xs.map (fun s ↦ s.bass.pitch) = [some ⟨.E,0,3⟩,some ⟨.B,0,2⟩,some ⟨.E,0,3⟩]

def contacts (xs : List Slice) := xs.take 1 ++ xs.drop 2

theorem both_descents : support (contacts first) ∧ support (contacts second) ∧
    ¬ support (contacts second).tail ∧ ¬ support (second.take 2 ++ second.drop 3) := by
  unfold support
  decide +kernel

open Musiclib.Syntax.Schenker in
theorem first_pitch_obstruction {b u : Voice} (l : Hierarchy.Line)
    (h : ((references u).map NoteRef.pitch).head? = some ⟨.E,0,4⟩) :
    ¬ Nonempty (Hierarchy.Fundamental ⟨⟨.E,0,3⟩,.major⟩ l b u) := by
  have diff : (Hierarchy.degrees ⟨⟨.E,0,3⟩,.major⟩ l).head? ≠ some ⟨.E,0,4⟩ := by
    cases l <;> decide +kernel
  rintro ⟨d⟩
  apply diff
  rw [← d.descent]
  exact d.upper.endpoints.1.symm.trans h

end R278

structure Decisions where
  keep : ℕ × Slice → Bool

def Decisions.apply (d : Decisions) (xs : List (ℕ × Slice)) := xs.filter d.keep

def trace (xs : List (ℕ × Slice)) : List Decisions → List (ℕ × Slice)
  | [] => xs
  | d :: ds => trace (d.apply xs) ds

theorem trace_sublist (xs : List (ℕ × Slice)) (ds : List Decisions) :
    (trace xs ds).Sublist xs := by
  induction ds generalizing xs with
  | nil => exact .refl _
  | cons d ds ih => exact (ih (d.apply xs)).trans List.filter_sublist

theorem trace_source (xs : List (ℕ × Slice)) (ds : List Decisions)
    (h : xs.Pairwise (fun a b ↦ a.1 < b.1)) :
    (trace xs ds).Pairwise (fun a b ↦ a.1 < b.1) ∧ ∀ x ∈ trace xs ds, x ∈ xs :=
  ⟨h.sublist (trace_sublist xs ds), fun _ hx ↦ (trace_sublist xs ds).subset hx⟩

end Musiclib.Syntax.Analysis.FullScore
