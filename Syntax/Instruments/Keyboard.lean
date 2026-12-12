import Syntax.Instruments.Ensemble

namespace Musiclib.Syntax.Instruments.Keyboard
open Musiclib.Core

inductive Hand where
  | left | right
  deriving DecidableEq

abbrev Finger := Fin 5

structure Player where
  keys : Band
  span : Hand → Finger → Finger → ℕ
  changeTime : Duration

structure Fingering where
  hand : Hand
  attack : Finger
  change : Option (Duration × Finger)

def Legal (player : Player) (n : Note) (f : Fingering) : Prop :=
  player.keys.contains n.pitch.chromatic ∧ n.start < n.stop ∧
  ∀ c ∈ f.change.toList, f.attack ≠ c.2 ∧ n.start < c.1 ∧ c.1 < n.stop ∧
    n.start + player.changeTime ≤ c.1 ∧ c.1 + player.changeTime ≤ n.stop

instance (player : Player) (n : Note) (f : Fingering) : Decidable (Legal player n f) := by
  unfold Legal
  infer_instance

structure Hold where
  key : ℤ
  hand : Hand
  finger : Finger
  start : Duration
  stop : Duration

def holds (n : Note) (f : Fingering) : List Hold :=
  match f.change with
  | none => [⟨n.pitch.chromatic, f.hand, f.attack, n.start, n.stop⟩]
  | some (t, next) => [⟨n.pitch.chromatic, f.hand, f.attack, n.start, t⟩,
      ⟨n.pitch.chromatic, f.hand, next, t, n.stop⟩]

def Hold.rank (a : Hold) : ℕ :=
  match a.hand with
  | .left => 4 - a.finger.val
  | .right => a.finger.val

abbrev Concurrent (a b : Hold) := a.start < b.stop ∧ b.start < a.stop

def Compatible (p : Player) (a b : Hold) : Prop :=
  Concurrent a b → a.key ≠ b.key ∧ (a.hand = b.hand → a.finger ≠ b.finger ∧
    (a.key < b.key ↔ a.rank < b.rank) ∧
    within (p.span a.hand a.finger b.finger) a.key b.key ∧
    within (p.span b.hand b.finger a.finger) a.key b.key)

instance (p : Player) : DecidableRel (Compatible p) := fun a b ↦ by
  unfold Compatible
  infer_instance

def Playable (p : Player) (s : Score) (plan : Note → Fingering) : Prop :=
  (∀ n ∈ notes s, Legal p n (plan n)) ∧
  ((notes s).flatMap fun n ↦ holds n (plan n)).Pairwise (Compatible p)

instance (p : Player) (s : Score) (plan : Note → Fingering) : Decidable (Playable p s plan) := by
  unfold Playable
  infer_instance

theorem substitution_covers (n : Note) (hand : Hand) (f g : Finger) (cut t : Duration)
    (start : n.start ≤ cut) (stop : cut ≤ n.stop) :
    (∃ a ∈ holds n ⟨hand, f, some (cut, g)⟩, a.start ≤ t ∧ t < a.stop) ↔ n.active t := by
  simp only [holds, List.mem_cons, List.not_mem_nil, or_false, Note.active]
  constructor
  · rintro ⟨a, rfl | rfl, h⟩
    · exact ⟨h.1, lt_of_lt_of_le h.2 stop⟩
    · exact ⟨le_trans start h.1, h.2⟩
  · rintro ⟨h₁, h₂⟩
    rcases lt_or_ge t cut with hc | hc
    · exact ⟨_, Or.inl rfl, h₁, hc⟩
    · exact ⟨_, Or.inr rfl, hc, h₂⟩

theorem span_obstruction {p : Player} {a b : Hold} (time : Concurrent a b)
    (hand : a.hand = b.hand) (tooFar : a.key + p.span a.hand a.finger b.finger < b.key) :
    ¬ Compatible p a b := by
  intro ok
  exact (not_le_of_gt tooFar) (((ok time).2 hand).2.2.1.2)

structure Pedal where
  down : Duration
  up : Duration
  ordered : down < up

abbrev Pedal.engaged (p : Pedal) (t : Duration) := p.down ≤ t ∧ t < p.up

def Pedal.release (p : Pedal) (n : Note) : Duration :=
  if p.engaged n.stop then p.up else n.stop

theorem Pedal.extends_iff (p : Pedal) (n : Note) :
    n.stop < p.release n ↔ p.engaged n.stop := by
  unfold release
  split
  · rename_i h
    exact ⟨fun _ ↦ h, fun _ ↦ h.2⟩
  · rename_i h
    exact ⟨fun lt ↦ False.elim (lt_irrefl _ lt), fun on ↦ False.elim (h on)⟩

theorem Pedal.preserves {n : Note} {t : Duration} (p : Pedal) (h : n.active t) :
    n.start ≤ t ∧ t < p.release n := by
  refine ⟨h.1, ?_⟩
  unfold release
  split
  · rename_i on
    exact lt_trans h.2 on.2
  · exact h.2

def Pedal.resonance (p : Pedal) (coupling : ℤ → ℤ → ℕ) (s : Score) (key : ℤ)
    (t : Duration) : ℕ :=
  if p.engaged t then
    ((notes s).map fun n ↦
      if n.start ≤ t ∧ t < p.release n ∧ n.pitch.chromatic ≠ key then
        coupling n.pitch.chromatic key else 0).sum
  else 0

theorem Pedal.damped {p : Pedal} (coupling : ℤ → ℤ → ℕ) (s : Score) (key : ℤ)
    {t : Duration} (h : p.up ≤ t) : p.resonance coupling s key t = 0 := by
  have off : ¬ p.engaged t := fun on ↦ (not_lt_of_ge h) on.2
  simp [resonance, off]

namespace Example

def pianist (width : ℕ) : Player := ⟨⟨21, 108⟩, fun _ _ _ ↦ width, 1⟩

def exchange : Score :=
  ⟨[⟨[.note ⟨.C, 0, 4⟩ 2]⟩, ⟨[.rest 1, .note ⟨.D, 0, 4⟩ 1]⟩, ⟨[.note ⟨.C, 0, 3⟩ 2]⟩]⟩

def plan (change : Option (Duration × Finger)) (n : Note) : Fingering :=
  match n.voice with
  | 0 => ⟨.right, 1, change⟩
  | 1 => ⟨.right, 1, none⟩
  | _ => ⟨.left, 4, none⟩

theorem substitution : Playable (pianist 12) exchange (plan (some (1, 0))) ∧
    ¬ Playable (pianist 12) exchange (plan none) ∧
    ¬ Playable (pianist 12) exchange (plan (some (2, 0))) := by decide +kernel

def octave : Score := ⟨[⟨[.note ⟨.C, 0, 4⟩ 1]⟩, ⟨[.note ⟨.C, 0, 5⟩ 1]⟩]⟩

def stretch (n : Note) : Fingering := ⟨.right, if n.voice = 0 then 0 else 4, none⟩

theorem span : Playable (pianist 12) octave stretch ∧ ¬ Playable (pianist 11) octave stretch := by
  decide +kernel

def sustain : Pedal := ⟨0, 3, by decide +kernel⟩

def coupling (source key : ℤ) : ℕ := if source + 12 = key then 5 else 0

theorem after_release : sustain.resonance coupling octave 72 2 = 5 ∧
    sustain.resonance coupling octave 72 3 = 0 := by decide +kernel

end Example
end Musiclib.Syntax.Instruments.Keyboard
