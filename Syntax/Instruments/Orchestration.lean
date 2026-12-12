import Syntax.Instruments.Ensemble
import Math.Sound.Scene

namespace Musiclib.Syntax.Instruments
open Musiclib.Core Musiclib.Sound Musiclib.Acoustics

inductive Desk where
  | flute | piccolo | clarinet | horn | trumpet | violin | viola | cello | bass
  deriving DecidableEq

inductive Technique where
  | ordinary | flutter | mute | pizzicato | sulPonticello | harmonic
  deriving DecidableEq

def Desk.player : Desk → Instrument
  | .flute => ⟨⟨0,0⟩,⟨60,93⟩⟩
  | .piccolo => ⟨⟨7,12⟩,⟨74,103⟩⟩
  | .clarinet => EnsembleExample.clarinet
  | .horn => ⟨⟨-4,-7⟩,⟨41,72⟩⟩
  | .trumpet => ⟨⟨-1,-2⟩,⟨52,82⟩⟩
  | .violin => ⟨⟨0,0⟩,⟨55,96⟩⟩
  | .viola => ⟨⟨0,0⟩,⟨48,84⟩⟩
  | .cello => ⟨⟨0,0⟩,⟨36,76⟩⟩
  | .bass => ⟨⟨-7,-12⟩,⟨28,60⟩⟩

def Desk.strings (d : Desk) : Bool := [Desk.violin,.viola,.cello,.bass].contains d

def Desk.canPlay (d : Desk) (n : Note) : Technique → Bool
  | .ordinary => true
  | .flutter => [Desk.flute,.piccolo,.trumpet].contains d && decide (n.start + 1 ≤ n.stop)
  | .mute => d.strings || d == .horn || d == .trumpet
  | .pizzicato => d.strings && decide (n.stop ≤ n.start + 2)
  | .sulPonticello => d.strings
  | .harmonic => d.strings && decide (d.player.compass.low + 12 ≤ n.pitch.chromatic)

structure Chair where
  desk : Desk
  music : Voice
  articulation : Technique
  gain : ℕ
  bands : ℤ → ℕ → ℕ

def Chair.part (x : Chair) : Part := ⟨x.desk.player,x.music,x.bands,x.gain⟩

def Chair.valid (x : Chair) : Bool :=
  let ns := line 0 (x.desk.player.concertVoice x.music)
  decide (x.desk.player.inRange x.music) && !ns.isEmpty &&
    ns.all (fun n ↦ x.desk.canPlay n x.articulation)

def doubles (a b : Chair) (shift : Interval) : Bool :=
  let u := a.desk.player.concertVoice a.music
  let v := b.desk.player.concertVoice b.music
  let moved : Instrument := ⟨shift,a.desk.player.compass⟩
  a.valid && b.valid && decide (moved.concertVoice u = v)

def blend (xs : List Chair) (t : Duration) (low high : ℕ) : Option ℚ :=
  let ps := xs.map Chair.part
  let a := mix ps t low
  let b := mix ps t high
  if a + b = 0 then none else some ((b : ℚ) / (a + b : ℕ))

def tutti (s : Score) (xs : List Chair) : Bool :=
  decide (2 ≤ xs.length) && xs.all Chair.valid &&
    decide (concertScore (xs.map Chair.part) = s) &&
    xs.zipIdx.all (fun x ↦ (notes s).any fun n ↦ (line x.2 x.1.music).any fun m ↦
      decide (m.overlaps n ∧ m.voice ≠ n.voice))

structure Calibration (lead : Part) (back : List Part) (t : Duration) (band : ℕ)
    (m : MaskingModel) (s : Spectrum) (p : Partial) (w : ℝ) : Prop where
  above : m.quietPower < p.2.val ^ 2
  leadScale : (p.2.val ^ 2 - m.quietPower) / m.ratio = (lead.level t band : ℝ)
  backScale : bandPower s p.1 w = (mix back t band : ℝ)

theorem masking_boundary {lead : Part} {back : List Part} {a n : Note} {band : ℕ}
    {m : MaskingModel} {s : Spectrum} {p : Partial} {w : ℝ}
    (ha : a ∈ notes (writtenScore (lead :: back))) (hn : n ∈ line 0 lead.written)
    (ht : n.active a.start) (h : Balanced lead back band 0)
    (c : Calibration lead back a.start band m s p w) :
    m.Masked s p w ↔ lead.level a.start band = mix back a.start band := by
  have bound : mix back a.start band ≤ lead.level a.start band := h a ha n hn ht
  rw [m.masked_iff s p w c.above,c.leadScale,c.backScale,Nat.cast_le]
  exact ⟨fun he ↦ le_antisymm he bound,fun he ↦ he.le⟩

theorem strict_clear {lead : Part} {back : List Part} {a n : Note} {band : ℕ}
    {m : MaskingModel} {s : Spectrum} {p : Partial} {w : ℝ}
    (ha : a ∈ notes (writtenScore (lead :: back))) (hn : n ∈ line 0 lead.written)
    (ht : n.active a.start) (h : Balanced lead back band 1)
    (c : Calibration lead back a.start band m s p w) : ¬ m.Masked s p w := by
  have eq := masking_boundary ha hn ht (balance_weaken h (Nat.zero_le 1)) c
  have := h a ha n hn ht
  rw [eq]
  omega

namespace Orchestra

def flute : Chair := ⟨.flute,⟨[.note ⟨.D,0,4⟩ 2]⟩,.flutter,1,fun _ b ↦ if b = 0 then 1 else 3⟩
def piccolo : Chair := { flute with desk := .piccolo }
def cello : Chair := ⟨.cello,⟨[.note ⟨.D,0,3⟩ 2]⟩,.pizzicato,1,fun _ _ ↦ 2⟩

theorem doubling : doubles flute piccolo ⟨7,12⟩ = true ∧ doubles flute piccolo ⟨0,0⟩ = false ∧
    Chair.valid { flute with articulation := .pizzicato } = false ∧
    tutti (concertScore [flute.part,cello.part]) [flute,cello] = true ∧
    blend [flute,cello] 1 0 1 = some (5 / 8) ∧ blend [flute,cello] 2 0 1 = none := by
  decide +kernel

end Orchestra
end Musiclib.Syntax.Instruments
