import Syntax.Polyphony.Free
import Syntax.FiniteSynthesis

namespace Musiclib.Syntax.Polyphony.JointChoice
open Musiclib.Core Musiclib.Meter

structure Search where
  plan : Plan
  choices : List (List Voice)
  cost : Score → ℕ

def Search.domain (p : Search) : List Score :=
  (FiniteSynthesis.selections p.choices).map Score.mk

def vertical (f : Frame) : Bool := ((Trio.mk 0 1 2).chord f).any Chord.triad

def accepts (plan : Plan) (s : Score) : Bool :=
  match s.voices.length with
  | 2 => decide (Free plan s)
  | 3 => decide (Free plan s) && (frames plan s).all vertical
  | _ => false

theorem all_pairs {plan : Plan} {s : Score} (h : accepts plan s = true) : Free plan s := by
  unfold accepts at h
  split at h
  · exact of_decide_eq_true h
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  · contradiction

theorem all_triples {plan : Plan} {s : Score} (h : accepts plan s = true)
    (three : s.voices.length = 3) : ∀ f ∈ frames plan s, vertical f = true := by
  unfold accepts at h
  split at h
  · omega
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  · contradiction

def Search.winners (p : Search) : List Score :=
  let good := p.domain.filter (accepts p.plan)
  good.filter fun s ↦ good.all fun t ↦ decide (p.cost s ≤ p.cost t)

theorem optimal {p : Search} {s : Score} (h : s ∈ p.winners) :
    s ∈ p.domain ∧ Free p.plan s ∧
      ∀ t ∈ p.domain, accepts p.plan t = true → p.cost s ≤ p.cost t := by
  obtain ⟨mem,best⟩ := List.mem_filter.mp h
  obtain ⟨candidate,valid⟩ := List.mem_filter.mp mem
  refine ⟨candidate,all_pairs valid,?_⟩
  intro t ht ok
  exact of_decide_eq_true (List.all_eq_true.mp best t (List.mem_filter.mpr ⟨ht,ok⟩))

def count (s : Score) : ℕ := (s.voices.map fun v ↦ v.events.length).sum

private def c : Voice := ⟨[.note ⟨.C,0,3⟩ 4]⟩
private def d : Voice := ⟨[.note ⟨.D,0,3⟩ 4]⟩
private def e : Voice := ⟨[.note ⟨.E,0,3⟩ 4]⟩
private def repeated : Voice := ⟨[.note ⟨.E,0,3⟩ 2,.note ⟨.E,0,3⟩ 2]⟩
private def g : Voice := ⟨[.note ⟨.G,0,3⟩ 4]⟩
private def a : Voice := ⟨[.note ⟨.A,0,3⟩ 4]⟩

def duo : Search := ⟨Examples.four,[[c,d],[e,repeated]],count⟩
def trio : Search := ⟨Examples.four,[[c,d],[e,repeated],[g,a]],count⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem independent_choices : duo.domain.length = 4 ∧ trio.domain.length = 8 ∧
    (⟨[c,e]⟩ : Score) ∈ duo.winners ∧ (⟨[c,repeated]⟩ : Score) ∉ duo.winners ∧
    (⟨[c,e,g]⟩ : Score) ∈ trio.winners ∧ (⟨[c,repeated,g]⟩ : Score) ∉ trio.winners ∧
    accepts Examples.four Examples.shift = true ∧
    accepts Examples.four Examples.fifths = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ties_and_empty :
    let tied : Search := ⟨Examples.four,[[c,d],[e,g]],count⟩
    let impossible : Search := ⟨Examples.four,[[d],[e]],count⟩
    (⟨[c,e]⟩ : Score) ∈ tied.winners ∧ (⟨[c,g]⟩ : Score) ∈ tied.winners ∧
    impossible.domain ≠ [] ∧ impossible.winners = [] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Musiclib.Syntax.Polyphony.JointChoice
