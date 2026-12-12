import Syntax.Analysis.Hierarchy
import Syntax.Analysis.Reduction

namespace Musiclib.Syntax.Analysis
open Musiclib.Core Musiclib.Syntax.Schenker

namespace GTTM

def overlap (left right : Group) (count : ℕ) (heard : List Attack) : Bool :=
  let a := left.events
  let b := right.events
  decide (0 < count ∧ count < a.length ∧ count < b.length) &&
    decide (a.drop (a.length - count) = b.take count) && decide (a ++ b.drop count = heard) &&
    decide (heard.Pairwise (fun x y ↦ x.tick < y.tick))

def elision (left right : Group) (heard : List Attack) : Bool :=
  overlap left right 1 heard && left.events.getLast?.any (fun a ↦ a.bass.pitchClass == a.root)

structure Weights where
  gap : ℕ
  leap : ℕ
  beat : ℕ

def rating (w : Weights) (m : Meter) (a b : Attack) : ℕ :=
  w.gap * silence a b + w.leap * registerDistance a b + w.beat * m.strength b.tick

def preferred (w : Weights) (m : Meter) (xs : List Attack) (a b : Attack) : Bool :=
  let pairs := xs.zip xs.tail
  decide ((a,b) ∈ pairs) && pairs.all (fun p ↦ decide (rating w m p.1 p.2 ≤ rating w m a b))

theorem no_better_cut {w : Weights} {m : Meter} {xs : List Attack} {a b : Attack}
    (h : preferred w m xs a b = true) {c d : Attack} (hm : (c,d) ∈ xs.zip xs.tail) :
    rating w m c d ≤ rating w m a b :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (c,d) hm)

open Example in
theorem conflict :
    preferred ⟨3,0,1⟩ commonTime phrase.events inversion dominant = true ∧
    preferred ⟨1,0,3⟩ commonTime phrase.events inversion dominant = false ∧
    preferred ⟨1,0,3⟩ commonTime phrase.events dominant closing = true ∧
    elision (.block opening [inversion,dominant]) (.block dominant [closing]) phrase.events = true ∧
    elision (.block opening [inversion]) (.block dominant [closing]) phrase.events = false := by
  decide +kernel

end GTTM

namespace Continuity
open SATB

abbrev Transfer (a b : Frame) (i : Fin 4) :=
  (a.part i).pitch.letter = (b.part i).pitch.letter ∧
  (a.part i).pitch.alter = (b.part i).pitch.alter ∧
  (a.part i).pitch.octave ≠ (b.part i).pitch.octave

abbrev Unfolding (a b c : Frame) (i j : Fin 4) :=
  i ≠ j ∧ i ≠ 3 ∧ j ≠ 3 ∧ (a.part i).pitch ≠ (a.part j).pitch ∧
  (a.part i).pitch = (c.part i).pitch ∧ (b.part i).pitch = (a.part j).pitch ∧
  Held a b c 3

abbrev Sustained (a b c : Frame) :=
  Held a b c 3 ∧ ∀ i : Fin 4, Held a b c i ∨ Linear a b c i ∨
    (a.part i).pitch = (c.part i).pitch ∧
      ((b.part i).pitch.chromatic - (a.part i).pitch.chromatic).natAbs ∈ [1,2] ∨
    Transfer a b i ∧ Transfer b c i ∨ ∃ j : Fin 4, Unfolding a b c i j

abbrev FixedExcept (a b : Frame) (i : Fin 4) := ∀ j, j ≠ i → a.part j = b.part j

def aboveBass (a : Frame) (i : Fin 4) :=
  (a.part i).pitch.pitchClass - (a.part 3).pitch.pitchClass

abbrev RepeatedFourth (a b c : Frame) (i : Fin 4) :=
  FixedExcept b c i ∧ (a.part i).pitch = (b.part i).pitch ∧
    (a.part i).index + 1 = (b.part i).index ∧ (b.part i).index + 1 = (c.part i).index ∧
    aboveBass a i = 0 ∧ aboveBass b i = 5 ∧ aboveBass c i = 4 ∧
    UpStep (c.part i).pitch (b.part i).pitch

abbrev DoubledRoot (a b c : Frame) (i : Fin 4) :=
  FixedExcept a b i ∧ aboveBass a i = 4 ∧ aboveBass b i = 0 ∧
    (a.part i).pitch = (a.part 0).pitch ∧ UpStep (c.part i).pitch (b.part i).pitch

abbrev InnerMotion (a b c : Frame) (i : Fin 4) :=
  (i = 1 ∨ i = 2) ∧ (RepeatedFourth a b c i ∨ DoubledRoot a b c i ∨
    FixedExcept a b i ∧ Linear a b c i)

inductive Layers : List Frame → List (List Frame) → List Frame → Prop where
  | done (xs) : Layers xs [] xs
  | step {xs ys levels zs} : SATB.Reduces xs ys → Layers ys levels zs → Layers xs (ys :: levels) zs
  | hold {pre post : List Frame} {a b c levels zs} : Sustained a b c →
      Layers (pre ++ a :: c :: post) levels zs →
      Layers (pre ++ a :: b :: c :: post) ((pre ++ a :: c :: post) :: levels) zs
  | inner {pre post : List Frame} {a b c levels zs} (i : Fin 4) : InnerMotion a b c i →
      Layers (pre ++ a :: c :: post) levels zs →
      Layers (pre ++ a :: b :: c :: post) ((pre ++ a :: c :: post) :: levels) zs

theorem Layers.retained {xs levels zs} (h : Layers xs levels zs) : zs.Sublist xs := by
  induction h with
  | done => exact .refl _
  | step hr _ ih => exact ih.trans hr.sublist
  | @hold pre post a b c _ _ _ _ ih =>
    exact ih.trans ((List.Sublist.cons_cons a (.cons b (.refl (c :: post)))).append_left pre)
  | @inner pre post a b c _ _ _ _ _ ih =>
    exact ih.trans ((List.Sublist.cons_cons a (.cons b (.refl (c :: post)))).append_left pre)

theorem verified_inners {s : Score} {xs levels zs} (h : Foreground s xs)
    (r : Layers xs levels zs) {f : Frame} (hf : f ∈ zs) (i : Fin 4) :
    ∃ e ∈ line s i, e.index = (f.part i).index ∧ e.pitch = some (f.part i).pitch ∧
      e.start ≤ f.start ∧ f.stop ≤ e.stop :=
  (h.2.2.1 f (r.retained.subset hf)).2 i

namespace Study

def notes (n : ℕ) : Fin 4 → SpelledPitch :=
  ![if n = 1 then ⟨.G,0,4⟩ else ⟨.C,0,5⟩,⟨.G,0,4⟩,
    if n = 3 then ⟨.E,0,3⟩ else ⟨.E,0,4⟩,⟨.C,0,3⟩]

def f (n : ℕ) : Frame := ⟨n,n+1,fun i ↦ ⟨n,notes n i⟩⟩
def score : Score := ⟨List.ofFn fun i : Fin 4 ↦
  ⟨(List.range 5).map fun n ↦ .note (notes n i) 1⟩⟩

theorem foreground : Foreground score [f 0,f 1,f 2,f 3,f 4] := by decide +kernel

theorem staged : Layers [f 0,f 1,f 2,f 3,f 4] [[f 0,f 2,f 3,f 4],[f 0,f 2,f 4]]
    [f 0,f 2,f 4] := by
  apply Layers.hold (pre := []) (post := [f 3,f 4]) (a := f 0) (b := f 1) (c := f 2)
  · decide +kernel
  apply Layers.hold (pre := [f 0]) (post := []) (a := f 2) (b := f 3) (c := f 4)
  · decide +kernel
  exact .done _

theorem inner_change : Unfolding (f 0) (f 1) (f 2) 0 1 ∧ Transfer (f 2) (f 3) 2 ∧
    ¬ Transfer (f 2) (f 3) 1 := by decide +kernel

end Study

namespace Bach
open SATB.R278 Hierarchy GTTM

def b : Voice := score.voices[3]?.getD ⟨[]⟩
def u : Voice := score.voices[0]?.getD ⟨[]⟩
private def outer (i : Fin 4) : IndexedMelody := span .right (f0.part i) (f2.part i) (f5.part i)

def reduction : Fundamental ⟨⟨.E,0,3⟩,.major⟩ .third b u where
  bass := ⟨outer 3,[],outer 3,by decide +kernel,.finish (.refl _)⟩
  upper := ⟨outer 0,[],outer 0,by decide +kernel,.finish (.refl _)⟩
  descent := by decide +kernel
  support := by decide +kernel
  aligned := by decide +kernel

def attack (f : Frame) (tick length : ℕ) : Attack :=
  ⟨tick,length,(f.part 3).pitch,(f.part 0).pitch,(f.part 3).pitch.pitchClass⟩

def group : Group := .block (attack f0 0 1) [attack f2 1 2,attack f5 3 1]
def tree : Tree := .join .right (.join .left (.event (attack f0 0 1))
  (.event (attack f2 1 2))) (.event (attack f5 3 1))

theorem four_layers : FourLayers 1 b u group (.duple (.duple .pulse)) tree tree := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem held_dominant : reduction.upper.indices = [0,1,2] ∧ reduction.bass.indices = [0,1,2] ∧
    group.events.map Attack.tick = [0,1,3] ∧ f3.start = 2 ∧
    f3.part 0 = f2.part 0 ∧ f3.part 3 = f2.part 3 ∧ f3.part 1 ≠ f2.part 1 ∧
    Sync score f3 ∧ ¬ Sync score { f3 with part := f2.part } ∧
    ¬ Matches 1 b u [attack f0 0 1,attack f3 2 1,attack f5 3 1] := by decide +kernel

abbrev MajorSupport (f : Frame) :=
  (∀ i : Fin 4, aboveBass f i ∈ [0,4,7]) ∧
  (∃ i : Fin 4, aboveBass f i = 4) ∧ (∃ i : Fin 4, aboveBass f i = 7)

theorem inner_steps : Layers [f0,f1,f2,f3,f4,f5]
    [[f0,f1,f3,f4,f5],[f0,f3,f4,f5],[f0,f3,f5]] [f0,f3,f5] := by
  apply Layers.inner (pre := [f0]) (post := [f4,f5]) (a := f1) (b := f2) (c := f3) 1
  · decide +kernel
  apply Layers.inner (pre := []) (post := [f4,f5]) (a := f0) (b := f1) (c := f3) 1
  · decide +kernel
  apply Layers.inner (pre := [f0]) (post := []) (a := f3) (b := f4) (c := f5) 2
  · decide +kernel
  exact .done _

theorem inner_evidence : RepeatedFourth f1 f2 f3 1 ∧ DoubledRoot f0 f1 f3 1 ∧
    Linear f3 f4 f5 2 ∧ ¬ RepeatedFourth f1 f2 f3 2 ∧
    MajorSupport f0 ∧ MajorSupport f3 ∧ MajorSupport f5 ∧
    ¬ MajorSupport f2 ∧ ¬ MajorSupport f4 ∧
    (f1.part 1).index ≠ (f2.part 1).index ∧
    [f1,f2,f3,f4].map (original origin) =
      [[21,24,23,23],[22,25,24,24],[22,26,24,24],[22,26,25,24]] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem inner_events (f : Frame) (hf : f ∈ [f0,f3,f5]) (i : Fin 4) :
    ∃ e ∈ line score i, e.index = (f.part i).index ∧ e.pitch = some (f.part i).pitch ∧
      e.start ≤ f.start ∧ f.stop ≤ e.stop :=
  verified_inners R278.foreground inner_steps hf i

end Bach
end Continuity
end Musiclib.Syntax.Analysis
