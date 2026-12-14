import Syntax.Instruments.Transposition

namespace Musiclib.Syntax.Instruments.DecimalTransposition
open Musiclib.Core

abbrev Pitch := ℤ × ℚ

def decimal (units : ℤ) (places : ℕ) : ℚ := units / (10 : ℚ) ^ places

theorem decimal_injective (places : ℕ) : Function.Injective (fun n ↦ decimal n places) := by
  intro a b h
  have h10 : (10 : ℚ) ^ places ≠ 0 := by positivity
  have e : (a : ℚ) = b := by
    change (a : ℚ) / 10 ^ places = (b : ℚ) / 10 ^ places at h
    exact (div_left_inj' h10).mp h
  exact_mod_cast e

def embed (p : SpelledPitch) : Pitch := (p.diatonic, p.chromatic)

theorem embed_injective : Function.Injective embed := by
  intro p q h
  have e : (p.chromatic : ℚ) = q.chromatic := congrArg Prod.snd h
  exact SpelledPitch.ext_coordinates (congrArg Prod.fst h) (by exact_mod_cast e)

def shift (d : ℤ) (c : ℚ) (k : ℤ) : Pitch := (d + 7 * k, c + 12 * k)

def sound (t p : Pitch) : Pitch := (p.1 + t.1, p.2 + t.2)
def written (t q : Pitch) : Pitch := (q.1 - t.1, q.2 - t.2)

@[simp] theorem written_sound (t p : Pitch) : written t (sound t p) = p := by
  simp [written, sound]

@[simp] theorem sound_written (t q : Pitch) : sound t (written t q) = q := by
  simp [written, sound]

def withinBand (lo hi : ℚ) (p : Pitch) : Prop := lo ≤ p.2 ∧ p.2 ≤ hi

theorem range_iff (lo hi : ℚ) (t p : Pitch) :
    withinBand lo hi (sound t p) ↔ withinBand (lo - t.2) (hi - t.2) p := by
  simp only [withinBand, sound, sub_le_iff_le_add, le_sub_iff_add_le]

def rangeEquiv (lo hi : ℚ) (t : Pitch) :
    {p // withinBand (lo - t.2) (hi - t.2) p} ≃ {q // withinBand lo hi q} where
  toFun p := ⟨sound t p.val, (range_iff lo hi t _).mpr p.property⟩
  invFun q := ⟨written t q.val, (range_iff lo hi t _).mp
    (by rw [sound_written]; exact q.property)⟩
  left_inv p := Subtype.ext (written_sound t p.val)
  right_inv q := Subtype.ext (sound_written t q.val)

def integral (t : Interval) : Pitch := (t.diatonic, t.chromatic)

theorem shift_integral (d c k : ℤ) :
    shift d (decimal c 0) k = integral (Instrument.transpose d c k) := by
  simp [shift, decimal, integral, Instrument.transpose]

theorem sound_integral (i : Instrument) (p : SpelledPitch) :
    sound (integral i.toConcert) (embed p) = embed (i.sound p) := by
  simp [sound, integral, embed, Instrument.sound, Interval.applyTo]

theorem written_integral (i : Instrument) (q : SpelledPitch) :
    written (integral i.toConcert) (embed q) = embed (i.inverse.sound q) := by
  have e := sound_integral i (i.inverse.sound q)
  rw [Instrument.sound_inverse] at e
  rw [← e, written_sound]

theorem band_integral (b : Band) (p : SpelledPitch) :
    withinBand b.low b.high (embed p) ↔ b.contains p.chromatic := by
  simp [withinBand, embed, Band.contains]

theorem quarter_tone : sound (shift 0 (decimal 5 1) 0) (28, 60) = (28, 121 / 2) := by
  norm_num [sound, shift, decimal]

end Musiclib.Syntax.Instruments.DecimalTransposition
