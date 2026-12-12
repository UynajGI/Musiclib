import Syntax.IndexedReduction
import Mathlib.Data.Fin.VecNotation

/-! # 带谱面索引与共同时间窗的四声部归约

四行按 SATB 排列。每帧给定四个原谱事件的索引和拼写，并指定它们共同发声的非空区间。
在三个相邻帧中，上三声部各自保持、作级进，或两两交换，低音可作 I–V–I 分解。
-/

namespace Musiclib.Syntax.Schenker.SATB
open Musiclib.Core

structure Frame where
  start : Duration
  stop : Duration
  part : Fin 4 → NoteRef

def line (s : Score) (i : Fin 4) := timeline (s.voices[i.val]?.getD ⟨[]⟩)

abbrev Sync (s : Score) (a : Frame) := a.start < a.stop ∧ ∀ i : Fin 4,
  ∃ e ∈ line s i, e.index = (a.part i).index ∧ e.pitch = some (a.part i).pitch ∧
    e.start ≤ a.start ∧ a.stop ≤ e.stop

/-- 所有发声事件都必须在前景中出现，包括长音跨越多个帧的情形。-/
abbrev Foreground (s : Score) (xs : List Frame) :=
  s.voices.length = 4 ∧ 0 < xs.length ∧ (∀ a ∈ xs, Sync s a) ∧
  xs.Pairwise (fun a b ↦ a.stop ≤ b.start) ∧
  ∀ i : Fin 4, ∀ e ∈ line s i, e.pitch.isSome → ∃ a ∈ xs, (a.part i).index = e.index

abbrev Linear (a b c : Frame) (i : Fin 4) := Passing (a.part i).pitch (b.part i).pitch (c.part i).pitch

/-- 两声部以相反方向换位，允许八度移位，但排除同音类的平凡交换。-/
abbrev Exchange (a b c : Frame) (i j : Fin 4) :=
  i ≠ j ∧ Linear a b c i ∧ Linear a b c j ∧
  (a.part i).pitch.pitchClass ≠ (a.part j).pitch.pitchClass ∧
  (a.part i).pitch.pitchClass = (c.part j).pitch.pitchClass ∧
  (a.part j).pitch.pitchClass = (c.part i).pitch.pitchClass ∧
  ((c.part i).pitch.chromatic - (a.part i).pitch.chromatic) *
    ((c.part j).pitch.chromatic - (a.part j).pitch.chromatic) < 0

abbrev Bass (a b c : Frame) :=
  (b.part 3).pitch.pitchClass = (a.part 3).pitch.pitchClass + 7 ∧
  (c.part 3).pitch.pitchClass = (a.part 3).pitch.pitchClass

abbrev Held (a b c : Frame) (i : Fin 4) :=
  (a.part i).pitch = (b.part i).pitch ∧ (b.part i).pitch = (c.part i).pitch

inductive Rewrite (a b c : Frame) : Prop where
  | line (i : Fin 4) (moves : Linear a b c i) (others : ∀ j, j ≠ i → Held a b c j)
  | bass (moves : Bass a b c) (upper : ∀ i, i ≠ 3 → Held a b c i)
  | exchange (i j : Fin 4) (swap : Exchange a b c i j)
      (others : ∀ k, k ≠ i → k ≠ j → Held a b c k ∨ Linear a b c k ∨ (k = 3 ∧ Bass a b c))

inductive Reduces : List Frame → List Frame → Prop where
  | done (xs) : Reduces xs xs
  | drop {pre post a b c ys} : Rewrite a b c → Reduces (pre ++ a::c::post) ys →
      Reduces (pre ++ a::b::c::post) ys

theorem Reduces.sublist {xs ys} (h : Reduces xs ys) : ys.Sublist xs := by
  induction h with
  | done => exact .refl _
  | @drop pre post a b c ys _ _ ih =>
    exact ih.trans ((List.Sublist.cons_cons a (.cons b (.refl (c::post)))).append_left pre)

structure Reduction (s : Score) where
  surface : List Frame
  background : List Frame
  input : Foreground s surface
  steps : Reduces surface background

theorem Reduction.retained {s : Score} (R : Reduction s) {a} (ha : a ∈ R.background) :
    Sync s a := R.input.2.2.1 a (R.steps.sublist.subset ha)

namespace Example

def chord (i : Fin 3) : Fin 4 → SpelledPitch :=
  ![![⟨.C,0,5⟩,⟨.G,0,4⟩,⟨.E,0,4⟩,⟨.C,0,3⟩],
    ![⟨.D,0,5⟩,⟨.G,0,4⟩,⟨.D,0,4⟩,⟨.G,0,3⟩],
    ![⟨.E,0,5⟩,⟨.G,0,4⟩,⟨.C,0,4⟩,⟨.C,0,3⟩]] i

def frame (i : Fin 3) : Frame := ⟨i.val, i.val+1, fun j ↦ ⟨i.val, chord i j⟩⟩

def voice (j : Fin 4) : Voice := ⟨([0,1,2] : List (Fin 3)).map fun i ↦ .note (chord i j) 1⟩

def score : Score := ⟨[voice 0,voice 1,voice 2,voice 3]⟩

def reduction : Reduction score where
  surface := [frame 0,frame 1,frame 2]
  background := [frame 0,frame 2]
  input := by decide +kernel
  steps := .drop (pre := []) (post := []) (.exchange 0 2 (by decide +kernel)
    (by decide +kernel)) (.done _)

/-- 错拍的低音把第一个音推迟半拍。即使改用正确的音符索引，它也无法覆盖原时间窗。-/
def late : Score := ⟨[voice 0,voice 1,voice 2,⟨.rest (NNRat.divNat 1 2)::(voice 3).events⟩]⟩

theorem reject_late : ¬ Sync late { frame 0 with part := fun i ↦
    if i = 3 then ⟨1,chord 0 i⟩ else (frame 0).part i } := by
  decide +kernel

end Example
end Musiclib.Syntax.Schenker.SATB
