import Math.NeoRiemannian.CommonTones
import Syntax.Harmony.Cadences

namespace Musiclib.Syntax.Harmony.Reflection
open Musiclib.Core Musiclib.Math.SetTheory Musiclib.Math.NeoRiemannian.Triad
open Cadences Harmony.Examples
open scoped Pointwise

theorem roots : ∀ a r : PitchClass12,
    tiPerm (I a) (.major (r + 7)) = .minor (a - r - 7 + 5) ∧
    tiPerm (I a) (.major r) = .minor (a - r - 7) := by decide +kernel

theorem subdominant (k : Key) (p : SpelledPitch) :
    cadence .perfectAuthentic ⟨k,.natural 3 .triad,.root⟩ ⟨k,.natural 0 .triad,.root⟩ p =
      false := by
  simp [cadence, Analysis.dominant]

def pitchSet (x : Point) : PcSet := (x.notes.pitches.map SpelledPitch.pitchClass).toFinset

def dominant : Point := ⟨0,1,⟨cMajor,.primary .V,.root⟩,
  ⟨⟨.B,0,4⟩, ⟨.G,0,4⟩, ⟨.D,0,4⟩, ⟨.G,0,2⟩⟩⟩

def majorTonic : Point := ⟨1,2,tonic,⟨⟨.C,0,5⟩, ⟨.G,0,4⟩, ⟨.E,0,4⟩, ⟨.C,0,3⟩⟩⟩

def minorFourth : Point := ⟨0,1,⟨cMinor,.natural 3 .triad,.root⟩,
  ⟨⟨.C,0,5⟩, ⟨.A,-1,4⟩, ⟨.F,0,4⟩, ⟨.F,0,3⟩⟩⟩

def minorTonic : Point := ⟨1,2,⟨cMinor,.natural 0 .triad,.root⟩,
  ⟨⟨.C,0,5⟩, ⟨.G,0,4⟩, ⟨.E,-1,4⟩, ⟨.C,0,3⟩⟩⟩

theorem revoiced : I 7 • pitchSet dominant = pitchSet minorFourth ∧
    I 7 • pitchSet majorTonic = pitchSet minorTonic := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem plagal : full chorale .perfectAuthentic dominant majorTonic = true ∧
    full chorale .perfectAuthentic minorFourth minorTonic = false ∧
    full chorale .plagal minorFourth minorTonic = true := by
  constructor
  · decide +kernel
  constructor
  · simp [full, endsWithCadence, minorFourth, minorTonic, subdominant]
  decide +kernel

end Musiclib.Syntax.Harmony.Reflection
