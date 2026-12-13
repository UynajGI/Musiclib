import Syntax.Traditions.Pulse

namespace Musiclib.Syntax.Traditions.WestAfrica

open Musiclib.Core Musiclib.Math.Rhythm Pulse

def bell : Pattern 12 := {0, 2, 4, 5, 7, 9, 11}
def mainBeats : Pattern 12 := Pulse.even 12 4
def crossBeats : Pattern 12 := Pulse.even 12 6

theorem bell_phase : bell = rotate 11 (Euclidean.rhythm 12 7) := by
  rw [← even_eq_rhythm]
  decide +kernel

theorem three_over_two :
    mainBeats = {0, 3, 6, 9} ∧ crossBeats = {0, 2, 4, 6, 8, 10} ∧
    mainBeats ∩ crossBeats = {0, 6} ∧ bell ∩ mainBeats ∩ crossBeats = {0} := by
  decide +kernel

def parts (t : ℕ) : Bool × Bool × Bool :=
  (decide ((t : ZMod 12) ∈ bell), decide (t % 3 = 0), decide (t % 2 = 0))

theorem cycle_roles : ∀ t : Fin 12,
    parts t.val = (decide ((t.val : ZMod 12) ∈ bell),
      decide ((t.val : ZMod 12) ∈ mainBeats), decide ((t.val : ZMod 12) ∈ crossBeats)) ∧
    (parts t.val = (true, true, true) ↔ t.val = 0) := by decide +kernel

theorem parts_repeat (t : ℕ) : parts (t + 12) = parts t := by
  have h : ((t + 12 : ℕ) : ZMod 12) = (t : ZMod 12) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  have h₃ : (t + 12) % 3 = t % 3 := by omega
  have h₂ : (t + 12) % 2 = t % 2 := by omega
  simp only [parts, h, h₃, h₂]

theorem coincidence (t : ℕ) : (parts t).2 = (true, true) ↔ t % 6 = 0 := by
  simp [parts]
  omega

def ensemble (unit : Duration) (timeline main cross : Voice) : Bool :=
  fits unit bell timeline && fits unit mainBeats main && fits unit crossBeats cross

theorem ensemble_duration {unit : Duration} {timeline main cross : Voice}
    (h : ensemble unit timeline main cross = true) :
    Voice.elapsed timeline.events = Voice.elapsed main.events ∧
    Voice.elapsed main.events = Voice.elapsed cross.events := by
  simp only [ensemble, Bool.and_eq_true] at h
  exact ⟨synchronized h.1.1 h.1.2, synchronized h.1.2 h.2⟩

def echo (unit : Duration) (lead chorus : Voice) : Bool :=
  let calls := attacks 0 lead.events
  spans unit 12 lead && spans unit 12 chorus && decide (calls ≠ []) &&
    calls.all (fun t ↦ decide (t < 6 * unit)) &&
    decide (attacks 0 chorus.events = calls.map (· + 6 * unit))

theorem answer_origin {unit : Duration} {lead chorus : Voice} {t : Duration}
    (h : echo unit lead chorus = true) (ht : t ∈ attacks 0 chorus.events) :
    ∃ c ∈ attacks 0 lead.events, c < 6 * unit ∧ c + 6 * unit = t := by
  simp only [echo, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [h.2] at ht
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp ht
  exact ⟨c, hc, h.1.2 c hc, eq⟩

theorem answer_phase (p q : Pattern 12) (d : ZMod 12) :
    rotate d p = q ↔ p = rotate (-d) q := by
  constructor
  · intro h
    have e := congrArg (rotate (-d)) h
    simpa [rotate_add] using e
  · intro h
    have e := congrArg (rotate d) h
    simpa [rotate_add] using e

theorem phase_unique {n : ℕ} [NeZero n] (p : Pattern n) (allowed : Finset (ZMod n))
    (h : ∀ a ∈ allowed, ∀ b ∈ allowed, a-b ∈ Ensembles.stabilizer p → a=b) :
    (allowed.image fun d ↦ rotate d p).card = allowed.card :=
  Ensembles.unique_finite p allowed h

private def hit (d : Duration) : Event := .note ⟨.G, 0, 4⟩ d
private def timelinePart : Voice := ⟨[hit 2, hit 2, hit 1, hit 2, hit 2, hit 2, hit 1]⟩
private def steps : Voice := ⟨[hit 3, hit 3, hit 3, hit 3]⟩
private def drum : Voice := ⟨[hit 2, hit 2, hit 2, hit 2, hit 2, hit 2]⟩

theorem ensemble_examples :
    ensemble 1 timelinePart steps drum = true ∧
    ensemble 1 timelinePart steps ⟨[hit 2, hit 2, hit 2, hit 2, hit 3, hit 1]⟩ = false := by
  decide +kernel

theorem echo_examples :
    echo 1 ⟨[hit 2, hit 1, .rest 9]⟩ ⟨[.rest 6, hit 2, hit 1, .rest 3]⟩ = true ∧
    echo 1 ⟨[hit 2, hit 1, .rest 9]⟩ ⟨[.rest 6, hit 3, hit 1, .rest 2]⟩ = false := by
  decide +kernel

end Musiclib.Syntax.Traditions.WestAfrica
