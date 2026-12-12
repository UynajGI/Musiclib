import Math.Acoustics.Roughness
import Math.Performance.Tempo
import Math.Performance.Groove
import Lean.Data.Json

/-! # 以有理参数同时生成数学对象和可传输的音频请求 -/

namespace Musiclib.Audio
open Musiclib.Acoustics Musiclib.Performance Lean

abbrev Positive := { x : ℚ // 0 < x }

def rat (x : ℚ) := toJson (x.num, x.den)

noncomputable def real (x : Positive) : { a : ℝ // 0 < a } :=
  ⟨x.val, by exact_mod_cast x.2⟩

/-- 头部单列，保证频谱非空。拉伸模型以 1 为第一个分音的序号。-/
inductive Timbre where
  | explicit (first : Positive × Positive) (more : List (Positive × Positive))
  | stretch (base : Positive) (gamma : ℚ) (first : Positive) (more : List Positive)

noncomputable def Timbre.spectrum : Timbre → Spectrum
  | .explicit p ps => by
    classical
    let f := fun q : Positive × Positive ↦ (real q.1, real q.2)
    exact ⟨((p :: ps).map f).toFinset, ⟨f p, by simp⟩⟩
  | .stretch f γ a tail => stretchedSpectrum (n := tail.length) (real f) (γ : ℝ)
      (fun i ↦ real ((a :: tail).get i))

def Timbre.json : Timbre → Json
  | .explicit p ps => Json.mkObj [("partials", toJson ((p :: ps).map fun q ↦
      (rat q.1.val, rat q.2.val)))]
  | .stretch f γ a tail => Json.mkObj [("base", rat f.val), ("gamma", rat γ),
      ("amps", toJson ((a :: tail).map fun q ↦ rat q.val))]

structure Clock where
  ratio : ℚ
  valid : 1 ≤ ratio ∧ ratio ≤ 3
  rubato : Bool

noncomputable def Clock.warp (c : Clock) (x : ℝ) :=
  let y := Groove.swing ⟨c.ratio, by exact_mod_cast c.valid⟩ x
  if c.rubato then Tempo.wave y else y

structure Note where
  start : ℚ
  stop : ℚ
  valid : 0 ≤ start ∧ start < stop
  tone : Timbre

def Note.json (n : Note) := Json.mkObj [("start", rat n.start), ("stop", rat n.stop),
  ("tone", n.tone.json)]

def request (rate : ℕ) (secondsPerBeat : Positive) (clock : Clock) (notes : List Note) :=
  Json.mkObj [("rate", toJson rate), ("secondsPerBeat", rat secondsPerBeat.val),
    ("ratio", rat clock.ratio), ("rubato", toJson clock.rubato),
    ("notes", toJson (notes.map Note.json))]

structure Sound where
  start : ℚ
  stop : ℚ
  spectrum : Spectrum

noncomputable def Note.sound (n : Note) : Sound := ⟨n.start, n.stop, n.tone.spectrum⟩

/-- 编译时核对每个音的起止与频谱，以及整条时间曲线。运行时只保留有理参数。-/
structure Certified (spectral : List Note → Prop) (temporal : Clock → Prop) where
  notes : List Note
  clock : Clock
  sounds_eq : spectral notes
  warp_eq : temporal clock

abbrev Realization (sounds : List Sound) (warp : ℝ → ℝ) :=
  Certified (fun ns ↦ ns.map Note.sound = sounds) (fun c ↦ c.warp = warp)

def Certified.json {spectral : List Note → Prop} {temporal : Clock → Prop}
    (r : Certified spectral temporal) (rate : ℕ) (secondsPerBeat : Positive) :=
  request rate secondsPerBeat r.clock r.notes

theorem Realization.correct {sounds : List Sound} {warp : ℝ → ℝ} (r : Realization sounds warp)
    (rate : ℕ) (beat : Positive) :
    r.json rate beat = request rate beat r.clock r.notes ∧ r.notes.map Note.sound = sounds ∧
    ∀ t, r.clock.warp t = warp t :=
  ⟨rfl, r.sounds_eq, congrFun r.warp_eq⟩

private def one : Positive := ⟨1, by norm_num⟩
private def a : Positive := ⟨220, by norm_num⟩

def exampleNotes : List Note :=
  [⟨0,1/2,by norm_num,.explicit (a,one) [(⟨440,by norm_num⟩,⟨1/2,by norm_num⟩)]⟩,
   ⟨1/2,1,by norm_num,.stretch a 2 one [⟨1/2,by norm_num⟩]⟩]

theorem Clock.strict (c : Clock) : StrictMono c.warp := by
  intro x y h
  have hs := Groove.warp_strict Groove.straight
    (Groove.splitPoint ⟨c.ratio, by exact_mod_cast c.valid⟩) h
  unfold Clock.warp
  split
  · exact (strictMono_of_deriv_pos Tempo.wave_positive) hs
  · exact hs

def exampleClock : Clock := ⟨5/2, by norm_num, true⟩

noncomputable def exampleSounds : List Sound := exampleNotes.map Note.sound

noncomputable def exampleCurve : ℝ → ℝ := exampleClock.warp

def examplePerformance : Realization exampleSounds exampleCurve :=
  ⟨exampleNotes, exampleClock, rfl, rfl⟩

private def half : Positive := ⟨1/2, by norm_num⟩

noncomputable def sourceSpectrum : Spectrum :=
  stretchedSpectrum (n := 1) (real a) (3/2) (fun i ↦ real ([one, half].get i))

noncomputable def sourceCurve : ℝ → ℝ := Tempo.periodic.warp ∘ Groove.swing Groove.triplet

noncomputable def sourceSounds : List Sound := [⟨1/2, 2, sourceSpectrum⟩]

def stretchedNote : Note := ⟨1/2, 2, by norm_num, .stretch a (3/2) one [half]⟩

def tripletClock : Clock := ⟨2, by norm_num, true⟩

def stretchedPerformance : Realization sourceSounds sourceCurve where
  notes := [stretchedNote]
  clock := tripletClock
  sounds_eq := by
    have h : ((3/2 : ℚ) : ℝ) = 3/2 := by norm_num
    simp only [List.map_cons, List.map_nil, Note.sound, stretchedNote, Timbre.spectrum, h]
    rfl
  warp_eq := by
    have h : (⟨tripletClock.ratio, by exact_mod_cast tripletClock.valid⟩ : Groove.Ratio) =
        Groove.triplet := by
      apply Subtype.ext
      norm_num [tripletClock, Groove.triplet]
    funext t
    unfold Clock.warp
    rw [h]
    rfl

theorem reject_missing_partial (r : Realization sourceSounds sourceCurve) :
    r.notes ≠ [{ stretchedNote with tone := .explicit (a, one) [] }] := by
  intro e
  have h := r.sounds_eq
  rw [e] at h
  have hs : (Timbre.explicit (a, one) []).spectrum = sourceSpectrum :=
    congrArg Sound.spectrum (List.cons.inj h).1
  have hm : ∃ p ∈ sourceSpectrum.partials, p.2 = real half := by
    unfold sourceSpectrum stretchedSpectrum
    exact ⟨_, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩, rfl⟩
  rw [← hs] at hm
  obtain ⟨p, hp, ha⟩ := hm
  have he : p = (real a, real one) := by simpa [Timbre.spectrum] using hp
  rw [he] at ha
  have hc : (real one).val = (real half).val := congrArg Subtype.val ha
  norm_num [real, one, half] at hc

theorem reject_straight_clock (r : Realization sourceSounds sourceCurve) :
    r.clock ≠ ⟨1, by norm_num, true⟩ := by
  intro e
  have h := congrFun r.warp_eq (1/2)
  rw [e] at h
  let straightRatio : Groove.Ratio := ⟨((1 : ℚ) : ℝ), by norm_num⟩
  have he : Groove.swing straightRatio (1/2) = Groove.swing Groove.triplet (1/2) :=
    Tempo.periodic.warp.injective h
  rw [Groove.triplet_offbeat] at he
  change Groove.warp Groove.straight (Groove.splitPoint straightRatio) (1/2) = _ at he
  have hf : ⌊(1:ℝ)/2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  norm_num [Groove.warp, hf, Groove.phase, Groove.straight, Groove.splitPoint, straightRatio] at he

end Musiclib.Audio

open Musiclib.Audio

def main (args : List String) : IO Unit := do
  let beat : Positive := ⟨1, by norm_num⟩
  match args with
  | [] => IO.println (examplePerformance.json 48000 beat).compress
  | ["--stretched"] => IO.println (stretchedPerformance.json 48000 beat).compress
  | _ => throw (IO.userError "usage: Render.lean [--stretched]")
