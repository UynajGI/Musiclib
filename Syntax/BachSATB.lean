import Syntax.SATB

/-! # 两段巴赫众赞歌的 SATB 证书

按 music21 10.5.2 的 Riemenschneider 编号，经 `Services/Corpus/import_chorales.py`
合并延音。四分音符为一拍。事件索引含休止，均从零起，`origin` 是原谱各行起始索引。
`Services/Corpus/check_bach.py` 从 wheel 重建两段 `Score` 并交由内核比较。
-/

namespace Musiclib.Syntax.Schenker.SATB
open Musiclib.Core

/-- 把片段的局部帧映回四个原谱事件号。-/
def original (origin : Fin 4 → ℕ) (a : Frame) : List ℕ :=
  List.ofFn fun i ↦ origin i + (a.part i).index

namespace R011

/-- BWV 41.6 第 15 小节中 [57,60) 的部分。-/
def score : Score := ⟨[
  ⟨[.note ⟨.E,0,5⟩ 1,.note ⟨.D,0,5⟩ 1,.note ⟨.C,0,5⟩ 1]⟩,
  ⟨[.note ⟨.G,0,4⟩ 2,.note ⟨.G,0,4⟩ 1]⟩,
  ⟨[.note ⟨.C,0,4⟩ 1,.note ⟨.D,0,4⟩ 1,.note ⟨.E,0,4⟩ 1]⟩,
  ⟨[.note ⟨.C,0,4⟩ 1,.note ⟨.B,0,3⟩ 1,.note ⟨.A,0,3⟩ 1]⟩]⟩

def origin : Fin 4 → ℕ := ![46,53,57,63]

def f0 : Frame := ⟨0,1,![⟨0,⟨.E,0,5⟩⟩,⟨0,⟨.G,0,4⟩⟩,⟨0,⟨.C,0,4⟩⟩,⟨0,⟨.C,0,4⟩⟩]⟩
def f1 : Frame := ⟨1,2,![⟨1,⟨.D,0,5⟩⟩,⟨0,⟨.G,0,4⟩⟩,⟨1,⟨.D,0,4⟩⟩,⟨1,⟨.B,0,3⟩⟩]⟩
def f2 : Frame := ⟨2,3,![⟨2,⟨.C,0,5⟩⟩,⟨1,⟨.G,0,4⟩⟩,⟨2,⟨.E,0,4⟩⟩,⟨2,⟨.A,0,3⟩⟩]⟩

theorem exchange : Exchange f0 f1 f2 0 2 ∧ Held f0 f1 f2 1 ∧ Linear f0 f1 f2 3 := by
  decide +kernel

def reduction : Reduction score where
  surface := [f0,f1,f2]
  background := [f0,f2]
  input := by decide +kernel
  steps := .drop (pre := []) (post := []) (.exchange 0 2 exchange.1 (by decide +kernel)) (.done _)

theorem indices : reduction.surface.map (original origin) =
    [[46,53,57,63],[47,53,58,64],[48,54,59,65]] := by decide +kernel

/-- 女低音虽仍为 G4，下一次起音尚未到达。-/
theorem reject_repeated_pitch : ¬ Sync score
    ⟨1,2,![⟨1,⟨.D,0,5⟩⟩,⟨1,⟨.G,0,4⟩⟩,⟨1,⟨.D,0,4⟩⟩,⟨1,⟨.B,0,3⟩⟩]⟩ := by
  decide +kernel

end R011

namespace R278

private def half (n : ℕ) : Duration := NNRat.divNat n 2

/-- BWV 436 第 5 小节末拍至第 6 小节末 [20,24)。-/
def score : Score := ⟨[
  ⟨[.note ⟨.G,1,4⟩ 1,.note ⟨.F,1,4⟩ 2,.note ⟨.E,0,4⟩ 1]⟩,
  ⟨[.note ⟨.G,1,4⟩ (half 1),.note ⟨.E,0,4⟩ (half 1),.note ⟨.E,0,4⟩ 1,
    .note ⟨.D,1,4⟩ 1,.note ⟨.B,0,3⟩ 1]⟩,
  ⟨[.note ⟨.B,0,3⟩ 1,.note ⟨.B,0,3⟩ (half 3),.note ⟨.A,0,3⟩ (half 1),.note ⟨.G,1,3⟩ 1]⟩,
  ⟨[.note ⟨.E,0,3⟩ 1,.note ⟨.B,0,2⟩ 2,.note ⟨.E,0,3⟩ 1]⟩]⟩

def origin : Fin 4 → ℕ := ![21,23,23,23]

def f0 : Frame := ⟨0,half 1,
  ![⟨0,⟨.G,1,4⟩⟩,⟨0,⟨.G,1,4⟩⟩,⟨0,⟨.B,0,3⟩⟩,⟨0,⟨.E,0,3⟩⟩]⟩
def f1 : Frame := ⟨half 1,1,
  ![⟨0,⟨.G,1,4⟩⟩,⟨1,⟨.E,0,4⟩⟩,⟨0,⟨.B,0,3⟩⟩,⟨0,⟨.E,0,3⟩⟩]⟩
def f2 : Frame := ⟨1,2,![⟨1,⟨.F,1,4⟩⟩,⟨2,⟨.E,0,4⟩⟩,⟨1,⟨.B,0,3⟩⟩,⟨1,⟨.B,0,2⟩⟩]⟩
def f3 : Frame := ⟨2,half 5,
  ![⟨1,⟨.F,1,4⟩⟩,⟨3,⟨.D,1,4⟩⟩,⟨1,⟨.B,0,3⟩⟩,⟨1,⟨.B,0,2⟩⟩]⟩
def f4 : Frame := ⟨half 5,3,
  ![⟨1,⟨.F,1,4⟩⟩,⟨3,⟨.D,1,4⟩⟩,⟨2,⟨.A,0,3⟩⟩,⟨1,⟨.B,0,2⟩⟩]⟩
def f5 : Frame := ⟨3,4,![⟨2,⟨.E,0,4⟩⟩,⟨4,⟨.B,0,3⟩⟩,⟨3,⟨.G,1,3⟩⟩,⟨2,⟨.E,0,3⟩⟩]⟩

theorem foreground : Foreground score [f0,f1,f2,f3,f4,f5] := by decide +kernel

theorem indices : [f0,f3,f5].map (original origin) =
    [[21,23,23,23],[22,26,24,24],[23,27,26,25]] := by decide +kernel

/-- 只对 0、2、3 拍三个结构时点作判断。-/
theorem outer_voices : Linear f0 f3 f5 0 ∧ Bass f0 f3 f5 ∧ ¬ Exchange f0 f3 f5 1 2 := by
  decide +kernel

end R278
end Musiclib.Syntax.Schenker.SATB
