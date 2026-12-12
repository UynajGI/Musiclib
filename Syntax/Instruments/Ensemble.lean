import Syntax.RuleSet

namespace Musiclib.Syntax.Instruments
open Musiclib.Core

structure Note where
  voice : ℕ
  index : ℕ
  pitch : SpelledPitch
  start : Duration
  stop : Duration
  deriving DecidableEq

def line (i : ℕ) (v : Voice) : List Note :=
  (timeline v).filterMap fun e ↦ e.pitch.map fun p ↦ ⟨i, e.index, p, e.start, e.stop⟩

def notes (score : Score) : List Note :=
  score.voices.zipIdx.flatMap fun vi ↦ line vi.2 vi.1

abbrev Note.active (n : Note) (t : Duration) := n.start ≤ t ∧ t < n.stop

abbrev Note.overlaps (a b : Note) := a.start < b.stop ∧ b.start < a.stop

theorem overlap_of_active {a b : Note} {t : Duration} (ha : a.active t) (hb : b.active t) :
    a.overlaps b :=
  ⟨lt_of_le_of_lt ha.1 hb.2, lt_of_le_of_lt hb.1 ha.2⟩

structure Band where
  low : ℤ
  high : ℤ
  deriving DecidableEq

abbrev Band.contains (r : Band) (x : ℤ) := r.low ≤ x ∧ x ≤ r.high

abbrev within (distance : ℕ) (x y : ℤ) := x ≤ y + distance ∧ y ≤ x + distance

structure Instrument where
  toConcert : Interval
  compass : Band

def Instrument.sound (i : Instrument) (p : SpelledPitch) := i.toConcert.applyTo p

def Instrument.writtenRange (i : Instrument) : Band :=
  ⟨i.compass.low - i.toConcert.chromatic, i.compass.high - i.toConcert.chromatic⟩

theorem Instrument.range_iff (i : Instrument) (p : SpelledPitch) :
    i.compass.contains (i.sound p).chromatic ↔ i.writtenRange.contains p.chromatic := by
  simp only [Band.contains, sound, Interval.applyTo, SpelledPitch.chromatic_ofCoordinates,
    writtenRange]
  omega

theorem Instrument.interval (i : Instrument) (p q : SpelledPitch) :
    Interval.between (i.sound p) (i.sound q) = Interval.between p q := by
  have h := Interval.between_trans p (i.sound p) (i.sound q)
  rw [Interval.between_trans p q (i.sound q)] at h
  simp only [sound, Interval.between_applyTo] at h ⊢
  have hd := congrArg Interval.diatonic h
  have hc := congrArg Interval.chromatic h
  unfold Interval.between at hd hc ⊢
  dsimp only at hd hc
  congr 1 <;> omega

def Instrument.concertEvent (i : Instrument) : Event → Event
  | .note p d => .note (i.sound p) d
  | .rest d => .rest d

def Instrument.concertVoice (i : Instrument) (v : Voice) : Voice :=
  ⟨v.events.map i.concertEvent⟩

theorem Instrument.elapsed (i : Instrument) (v : Voice) :
    Voice.elapsed (i.concertVoice v).events = Voice.elapsed v.events := by
  have h : Event.duration ∘ i.concertEvent = Event.duration := by
    funext e
    cases e <;> rfl
  simp only [concertVoice, Voice.elapsed, List.map_map, h]

abbrev Instrument.inRange (i : Instrument) (v : Voice) :=
  (∀ e ∈ v.events, 0 < e.duration) ∧
    ∀ n ∈ line 0 v, i.writtenRange.contains n.pitch.chromatic

structure Part where
  instrument : Instrument
  written : Voice
  power : ℤ → ℕ → ℕ
  gain : ℕ

def writtenScore (ps : List Part) : Score := ⟨ps.map Part.written⟩

def concertScore (ps : List Part) : Score :=
  ⟨ps.map fun p ↦ p.instrument.concertVoice p.written⟩

abbrev Scored (s : Score) (ps : List Part) :=
  s = writtenScore ps ∧ ∀ p ∈ ps, p.instrument.inRange p.written

theorem concert_duration (ps : List Part) :
    (concertScore ps).duration = (writtenScore ps).duration := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change max (Voice.elapsed (p.instrument.concertVoice p.written).events)
      (concertScore ps).duration = max (Voice.elapsed p.written.events) (writtenScore ps).duration
    rw [Instrument.elapsed, ih]

def Part.level (p : Part) (t : Duration) (band : ℕ) : ℕ :=
  ((line 0 p.written).map fun n ↦
    if n.active t then p.gain * p.power (p.instrument.sound n.pitch).chromatic band else 0).sum

def mix (ps : List Part) (t : Duration) (band : ℕ) : ℕ :=
  (ps.map fun p ↦ p.level t band).sum

theorem mix_append (ps qs : List Part) (t : Duration) (band : ℕ) :
    mix (ps ++ qs) t band = mix ps t band + mix qs t band := by simp [mix]

abbrev Balanced (lead : Part) (back : List Part) (band margin : ℕ) :=
  ∀ a ∈ notes (writtenScore (lead :: back)), ∀ n ∈ line 0 lead.written, n.active a.start →
    mix back a.start band + margin ≤ lead.level a.start band

theorem balance_weaken {lead : Part} {back : List Part} {band m k : ℕ}
    (h : Balanced lead back band m) (hk : k ≤ m) : Balanced lead back band k := by
  intro a ha n hn ht
  have := h a ha n hn ht
  omega

theorem balance_obstruction {lead : Part} {back : List Part} {band m : ℕ} {a n : Note}
    (ha : a ∈ notes (writtenScore (lead :: back))) (hn : n ∈ line 0 lead.written)
    (ht : n.active a.start) (hl : lead.level a.start band < mix back a.start band + m) :
    ¬ Balanced lead back band m := fun h ↦ (not_le_of_gt hl) (h a ha n hn ht)

namespace EnsembleExample

def clarinet : Instrument := ⟨⟨-1, -2⟩, ⟨50, 82⟩⟩

def melody : Voice := ⟨[.note ⟨.C, 0, 4⟩ 2]⟩

def support : Voice := ⟨[.rest 1, .note ⟨.F, 0, 3⟩ 1]⟩

def lead : Part := ⟨clarinet, melody, fun _ b ↦ if b = 0 then 2 else 5, 1⟩

def backing : Part := ⟨⟨⟨0, 0⟩, ⟨48, 76⟩⟩, support, fun _ _ ↦ 3, 1⟩

theorem duet : Scored ⟨[melody, support]⟩ [lead, backing] ∧
    clarinet.sound ⟨.C, 0, 4⟩ = ⟨.B, -1, 3⟩ := by decide +kernel

theorem low_note : ¬ clarinet.inRange ⟨[.note ⟨.D, 0, 3⟩ 1]⟩ := by decide +kernel

theorem delayed_masking : Balanced lead [backing] 1 1 ∧ ¬ Balanced lead [backing] 0 1 := by
  decide +kernel

end EnsembleExample
end Musiclib.Syntax.Instruments
