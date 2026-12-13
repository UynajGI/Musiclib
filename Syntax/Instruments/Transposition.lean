import Syntax.Instruments.Orchestration
import Core.Frequency
import Math.Observation

namespace Musiclib.Syntax.Instruments
open Musiclib.Core Musiclib.Math.Observation

namespace Instrument

def inverse (i : Instrument) : Instrument :=
  ⟨⟨-i.toConcert.diatonic, -i.toConcert.chromatic⟩, i.writtenRange⟩

@[simp] theorem inverse_sound (i : Instrument) (p : SpelledPitch) :
    i.inverse.sound (i.sound p) = p := Interval.undo i.toConcert p

@[simp] theorem sound_inverse (i : Instrument) (p : SpelledPitch) :
    i.sound (i.inverse.sound p) = p := by
  rw [sound, sound, Interval.applyTo_comp]
  simp [inverse, Interval.applyTo]

theorem sound_iff (i : Instrument) (p q : SpelledPitch) :
    i.sound p = q ↔ p = i.inverse.sound q := by
  constructor <;> rintro rfl <;> simp

abbrev Written (i : Instrument) := {p : SpelledPitch // i.writtenRange.contains p.chromatic}
abbrev Concert (i : Instrument) := {p : SpelledPitch // i.compass.contains p.chromatic}

def rangeEquiv (i : Instrument) : i.Written ≃ i.Concert where
  toFun p := ⟨i.sound p.val, (i.range_iff p.val).mpr p.property⟩
  invFun q := ⟨i.inverse.sound q.val, (i.range_iff _).mp (by rw [sound_inverse]; exact q.property)⟩
  left_inv p := Subtype.ext (i.inverse_sound p.val)
  right_inv q := Subtype.ext (i.sound_inverse q.val)

theorem in_compass_iff (i : Instrument) (q : SpelledPitch) :
    i.compass.contains q.chromatic ↔ ∃! p : i.Written, i.sound p.val = q := by
  constructor
  · intro h
    let x : i.Concert := ⟨q, h⟩
    exact ⟨i.rangeEquiv.symm x, i.sound_inverse q,
      fun p hp ↦ Subtype.ext ((i.sound_iff _ _).mp hp)⟩
  · rintro ⟨p, rfl, _⟩
    exact (i.range_iff p.val).mpr p.property

theorem voice_inverse (i : Instrument) (v : Voice) :
    i.inverse.concertVoice (i.concertVoice v) = v := by
  have h : i.inverse.concertEvent ∘ i.concertEvent = id := by
    funext e
    cases e <;> simp [concertEvent]
  simp [concertVoice, List.map_map, h]

theorem inverse_voice (i : Instrument) (v : Voice) :
    i.concertVoice (i.inverse.concertVoice v) = v := by
  have h : i.concertEvent ∘ i.inverse.concertEvent = id := by
    funext e
    cases e <;> simp [concertEvent]
  simp [concertVoice, List.map_map, h]

theorem concert_iff (i : Instrument) (v w : Voice) :
    i.concertVoice v = w ↔ v = i.inverse.concertVoice w := by
  constructor
  · rintro rfl
    exact (i.voice_inverse v).symm
  · rintro rfl
    exact i.inverse_voice w

def octaveChange (k : ℤ) : Interval := ⟨7 * k, 12 * k⟩

def transpose (d c k : ℤ) : Interval := ⟨d + 7 * k, c + 12 * k⟩

theorem octave_change (d c k : ℤ) (p : SpelledPitch) :
    (transpose d c k).applyTo p = (octaveChange k).applyTo (Interval.applyTo ⟨d, c⟩ p) :=
  (Interval.applyTo_comp ⟨d, c⟩ (octaveChange k) p).symm

theorem octave_sound (p : SpelledPitch) (k : ℤ) :
    (octaveChange k).applyTo p = {p with octave := p.octave + k} := by
  apply SpelledPitch.ext_coordinates
  · simp only [Interval.applyTo, SpelledPitch.diatonic_ofCoordinates, octaveChange]
    simp only [SpelledPitch.diatonic]
    ring
  · simp only [Interval.applyTo, SpelledPitch.chromatic_ofCoordinates, octaveChange]
    simp only [SpelledPitch.chromatic]
    ring

def doubling (a : Chair) (shift : Interval) : Voice :=
  let i : Instrument := ⟨shift, a.desk.player.compass⟩
  i.concertVoice (a.desk.player.concertVoice a.music)

theorem doubles_iff (a b : Chair) (shift : Interval) :
    doubles a b shift = true ↔ a.valid = true ∧ b.valid = true ∧
      b.music = b.desk.player.inverse.concertVoice (doubling a shift) := by
  change (a.valid && b.valid &&
    decide (doubling a shift = b.desk.player.concertVoice b.music)) = true ↔ _
  rw [← concert_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨Eq.symm, Eq.symm⟩)

theorem octave_double (a b : Chair) (above : Bool) :
    let k : ℤ := if above then 1 else -1
    doubles a b (octaveChange k) = true →
      a.valid = true ∧ b.valid = true ∧
      Voice.elapsed a.music.events = Voice.elapsed b.music.events := by
  intro k h
  obtain ⟨ha, hb, e⟩ := (doubles_iff _ _ _).mp h
  refine ⟨ha, hb, ?_⟩
  rw [e, elapsed, doubling, elapsed, elapsed]

def heard (i : Instrument) (table : i.Concert → Frequency) (p : i.Written) :=
  table (i.rangeEquiv p)

theorem decode_iff (i : Instrument) (table : i.Concert → Frequency) :
    (∃! f, Factors (i.heard table) id f) ↔ Function.Injective table := by
  rw [unique_factor_iff]
  constructor
  · intro h x y e
    obtain ⟨p, rfl⟩ := i.rangeEquiv.surjective x
    obtain ⟨q, rfl⟩ := i.rangeEquiv.surjective y
    exact congrArg i.rangeEquiv (h p q e)
  · exact fun h _ _ e ↦ i.rangeEquiv.injective (h e)

theorem enharmonic (table : ℤ → Frequency) :
    let i := Desk.flute.player
    ¬ ∃! f, Factors (i.heard fun q ↦ table q.val.chromatic) id f := by
  intro i
  rw [decode_iff]
  let p : i.Concert := ⟨⟨.C, 1, 4⟩, by unfold i; decide +kernel⟩
  let q : i.Concert := ⟨⟨.D, -1, 4⟩, by unfold i; decide +kernel⟩
  intro h
  have he : p.val.chromatic = q.val.chromatic := by
    change (SpelledPitch.mk .C 1 4).chromatic = (SpelledPitch.mk .D (-1) 4).chromatic
    decide +kernel
  have ne : p.val ≠ q.val := by
    change SpelledPitch.mk .C 1 4 ≠ SpelledPitch.mk .D (-1) 4
    decide
  exact ne (congrArg Subtype.val (@h p q (congrArg table he)))

noncomputable def retune (f : ℤ → Frequency) (p : SpelledPitch) : Frequency :=
  if p.chromatic = 64 then (⟨5 / 4, by norm_num⟩ : Frequency) * f 60
  else if p.chromatic = 71 then (⟨81 / 64, by norm_num⟩ : Frequency) * f 67
  else f p.chromatic

theorem unequal_thirds (f : ℤ → Frequency) :
    Interval.between ⟨.C, 0, 4⟩ ⟨.E, 0, 4⟩ = Interval.between ⟨.G, 0, 4⟩ ⟨.B, 0, 4⟩ ∧
    retune f ⟨.E, 0, 4⟩ / retune f ⟨.C, 0, 4⟩ ≠ retune f ⟨.B, 0, 4⟩ / retune f ⟨.G, 0, 4⟩ := by
  refine ⟨by decide +kernel, ?_⟩
  change (⟨5 / 4, by norm_num⟩ : Frequency) * f 60 / f 60 ≠
    (⟨81 / 64, by norm_num⟩ : Frequency) * f 67 / f 67
  rw [mul_div_cancel_right, mul_div_cancel_right]
  intro h
  have e := congrArg (fun x : Frequency ↦ x.val) h
  norm_num at e

theorem piccolo :
    Desk.piccolo.player.sound ⟨.D, 0, 4⟩ = ⟨.D, 0, 5⟩ ∧
    Desk.piccolo.player.inverse.sound ⟨.D, 0, 5⟩ = ⟨.D, 0, 4⟩ ∧
    ¬ Desk.piccolo.player.writtenRange.contains (SpelledPitch.mk .C 0 4).chromatic := by
  decide +kernel

end Instrument
end Musiclib.Syntax.Instruments
