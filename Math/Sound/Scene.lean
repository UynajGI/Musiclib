import Math.Sound.VirtualPitch
import Math.Sound.Timbre
import Math.Sound.Room

noncomputable section
namespace Musiclib.Sound.Scene
open Musiclib.Core Musiclib.Acoustics

structure Coupling where
  own : ℝ
  spring : ℝ
  positive : 0 < own
  passive : 0 ≤ spring

def stiffness (c : Coupling) (x y : ℝ) :=
  (c.own * x + c.spring * (x - y),c.own * y + c.spring * (y - x))

def normal (c : Coupling) (x y square : ℝ) :=
  (x ≠ 0 ∨ y ≠ 0) ∧ stiffness c x y = (square * x,square * y)

theorem modes (c : Coupling) : normal c 1 1 c.own ∧ normal c 1 (-1) (c.own + 2 * c.spring) := by
  simp [normal,stiffness]
  ring_nf
  simp

theorem split_iff (c : Coupling) : c.own < c.own + 2 * c.spring ↔ 0 < c.spring := by
  constructor <;> intro h <;> linarith

def intensity (watts radius : ℝ) : ℝ := watts / (4 * Real.pi * radius ^ 2)

theorem spreading (watts r : ℝ) : intensity watts (2 * r) = intensity watts r / 4 := by
  simp only [intensity, div_eq_mul_inv, mul_pow, mul_inv_rev]
  ring

structure Path where
  distance : ℕ
  positive : 0 < distance
  reflection : ℝ
  passive : |reflection| ≤ 1

def response (samplesPerUnit : ℕ) (p : Path) : Signal :=
  tap (p.distance * samplesPerUnit) (p.reflection / (p.distance : ℝ))

def room (samplesPerUnit : ℕ) (paths : List Path) : Signal :=
  (paths.map (response samplesPerUnit)).sum

theorem propagation (k : ℕ) (p : Path) (ps : List Path) (x : Signal) (n : ℕ) :
    convolve (room k (p :: ps)) x n =
      (if p.distance * k ≤ n then p.reflection / p.distance * x (n - p.distance * k) else 0) +
        convolve (room k ps) x n := by
  simp only [room,List.map_cons,List.sum_cons,convolve_add,Pi.add_apply,response,convolve_tap]

theorem delay :
    let direct : Path := ⟨2,by decide,1,by norm_num⟩
    let echo : Path := ⟨4,by decide,1 / 2,by norm_num⟩
    let y := convolve (room 1 [direct,echo]) impulse
    y 1 = 0 ∧ y 2 = 1 / 2 ∧ y 4 = 1 / 8 := by
  have hz : convolve (room 1 []) impulse = 0 := by
    funext n
    simp [room,convolve]
  simp only [propagation,hz]
  norm_num [impulse,tap]

structure Radiation where
  pressureRatio : ℝ
  positive : 0 ≤ pressureRatio

def Radiation.atListener (d : Radiation) (watts radius : ℝ) :=
  intensity watts radius * d.pressureRatio ^ 2

theorem Radiation.farther (d : Radiation) (watts radius : ℝ) :
    d.atListener watts (2 * radius) = d.atListener watts radius / 4 := by
  rw [Radiation.atListener, spreading, Radiation.atListener]
  ring

def directedRoom (k : ℕ) (d : Radiation) (ps : List Path) : Signal :=
  fun n ↦ d.pressureRatio * room k ps n

theorem isotropic (k : ℕ) (ps : List Path) (w r : ℝ) :
    let d : Radiation := ⟨1,by norm_num⟩
    directedRoom k d ps = room k ps ∧ d.atListener w r = intensity w r := by
  constructor
  · funext n
    simp [directedRoom]
  · simp [Radiation.atListener]

theorem shadow (k : ℕ) (ps : List Path) (w r : ℝ) :
    let d : Radiation := ⟨0,le_rfl⟩
    directedRoom k d ps = 0 ∧ d.atListener w r = 0 := by
  constructor
  · funext n
    simp [directedRoom]
  · simp [Radiation.atListener]

structure Decay where
  forward : ℝ
  backward : ℝ
  pos : 0 < forward ∧ 0 < backward

def retained (d : Decay) (lag : ℝ) : ℝ :=
  1 / (1 + |lag| * (if 0 ≤ lag then d.forward else d.backward))

def temporal (m : MaskingModel) (d : Decay) (lag : ℝ) (s : Spectrum) (p : Partial) (w : ℝ) :=
  m.quietPower < p.2.val ^ 2 ∧
  p.2.val ^ 2 ≤ m.quietPower + m.ratio * bandPower s p.1 w * retained d lag

theorem coincident (m : MaskingModel) (d : Decay) (s : Spectrum) (p : Partial) (w : ℝ) :
    temporal m d 0 s p w ↔ m.Masked s p w := by
  simp [temporal,retained,MaskingModel.Masked,MaskingModel.threshold]

theorem asymmetry :
    let d : Decay := ⟨1,3,by norm_num⟩
    let m : MaskingModel := ⟨0,1 / 2,by norm_num,by norm_num⟩
    let p : Partial := (⟨440,by norm_num⟩,⟨1,by norm_num⟩)
    let s := pureTone (p.1,⟨2,by norm_num⟩)
    temporal m d 1 s p 100 ∧ ¬ temporal m d (-1) s p 100 := by
  norm_num [temporal,retained,bandPower,inBandPower,pureTone]

structure Observation where
  start : ℝ
  pitch : Frequency
  color : Timbre

def cue (a b : Observation) (pitchWeight colorWeight : ℝ) : ℝ :=
  pitchWeight * |a.pitch.val - b.pitch.val| + colorWeight * a.color.distance b.color

def coherent (events : List Observation) (gap limit p c : ℝ) :=
  0 ≤ p ∧ 0 ≤ c ∧ 2 ≤ events.length ∧ ∀ ab ∈ events.zip events.tail,
    0 < ab.2.start - ab.1.start ∧ ab.2.start - ab.1.start ≤ gap ∧ cue ab.1 ab.2 p c ≤ limit

def grounded (x : Observation) (s : Spectrum) (e : Envelope) (ref : Frequency)
    (time : {t : ℝ // 0 < t}) (width : ℝ) :=
  IsFundamental s x.pitch ∧ x.color = describe s e ref time x.pitch width

theorem streaming :
    let a : Observation := ⟨0,⟨440,by norm_num⟩,⟨1,0,1⟩⟩
    let b : Observation := ⟨1,⟨442,by norm_num⟩,⟨1,0,1⟩⟩
    coherent [a,b] 1 2 1 1 ∧ ¬ coherent [a,{b with color := ⟨2,0,1⟩}] 1 2 1 1 := by
  norm_num [coherent,cue,Timbre.distance]

end Musiclib.Sound.Scene
