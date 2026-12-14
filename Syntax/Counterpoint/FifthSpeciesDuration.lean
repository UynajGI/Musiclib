import Syntax.Counterpoint.Conflicts

namespace Musiclib.Syntax.Counterpoint.Species.FifthSpeciesDuration

open Musiclib.Core

-- Open Music Theory, embellishingTones.md:58（a907aa0，见 PLAN4-Sources 31.3）：
-- 协和准备音跨和声变化保持，随后在同一和声下行级进解决。
-- 本练习另要求准备切片从原音起点开始，延留时长不超过准备时长。
abbrev Preparation (l s r : Slice) :=
  l.cp = s.cp ∧ r.cf = s.cf ∧ l.start = s.cp.start ∧ l.start < s.start ∧
  l.stop = s.start ∧ l.cf.stop = s.start ∧ s.start = s.cf.start ∧
  s.start < r.start ∧ s.stop = r.start ∧ s.cp.stop = r.start ∧
  r.cp.start = r.start ∧ r.start < r.stop ∧ r.stop ≤ s.cf.stop ∧
  r.start - s.start ≤ s.start - l.start

theorem duration_split {l s r : Slice} (h : Preparation l s r) :
    s.cp.event.duration = (s.start - l.start) + (r.start - s.start) ∧
    r.start ≤ s.start + (s.start - l.start) ∧ r.start < s.cf.stop := by
  obtain ⟨_, _, onset, before, _, _, _, after, _, release, _, pos, bound, len⟩ := h
  refine ⟨?_, ?_, pos.trans_le bound⟩
  · apply add_left_cancel (a := s.cp.start)
    rw [← add_assoc, ← onset, add_tsub_cancel_of_le before.le, add_tsub_cancel_of_le after.le]
    rw [onset]
    exact release
  · rw [add_comm]
    exact tsub_le_iff_right.mp len

def Treatment (l s r : Slice) (a b c d e : SpelledPitch) :=
  Allowed .third l s r a b c d e ∨ (Suspension l s r a b c d e ∧ Preparation l s r)

variable {l s r : Slice} {a b c d e : SpelledPitch}

theorem treatment_iff : Treatment l s r a b c d e ↔
    Allowed .fifth l s r a b c d e ∧ (s.start = s.cf.start → Preparation l s r) := by
  constructor
  · rintro ((⟨w, dir⟩ | ⟨w, back⟩) | ⟨sus, prep⟩)
    · exact ⟨.inl ⟨w, dir⟩, fun h ↦ (w.1.ne h.symm).elim⟩
    · exact ⟨.inr (.inl ⟨w, back⟩), fun h ↦ (w.1.ne h.symm).elim⟩
    · exact ⟨.inr (.inr sus), fun _ ↦ prep⟩
  · rintro ⟨pass | neighbor | sus, h⟩
    · exact .inl (.inl pass)
    · exact .inl (.inr neighbor)
    · exact .inr ⟨sus, h sus.2.1⟩

theorem weak_iff (h : s.cf.start < s.start) :
    Treatment l s r a b c d e ↔ Allowed .fifth l s r a b c d e := by
  rw [treatment_iff]
  simp [h.ne.symm]

theorem weak_ornament_iff (h : s.cf.start < s.start) :
    Treatment l s r a b c d e ↔
      s.cp.start = s.start ∧ Stable a b ∧ Stable d e ∧ Step b c ∧ Step c e ∧
      (motion b c = motion c e ∨ e = b) := by
  have no : ¬ Suspension l s r a b c d e := fun sus ↦ h.ne sus.2.1.symm
  rw [Treatment, or_iff_left (fun x ↦ no x.1)]
  simp only [Allowed, Weak, h, true_and, ← and_or_left, and_assoc]

theorem downbeat_iff (h : s.start = s.cf.start) :
    Treatment l s r a b c d e ↔ Suspension l s r a b c d e ∧ Preparation l s r := by
  refine ⟨?_, .inr⟩
  rintro ((⟨w, _⟩ | ⟨w, _⟩) | sus)
  · exact (w.1.ne h.symm).elim
  · exact (w.1.ne h.symm).elim
  · exact sus

theorem original_event {cf cp : Voice} (hl : l ∈ (CounterpointInput.ofVoices cf cp).slices)
    (hs : s ∈ (CounterpointInput.ofVoices cf cp).slices) (beat : s.start = s.cf.start)
    (ok : Allowed .fifth l s r a b c d e) : l.cp = s.cp := by
  apply (Window.same_event hl hs).mp
  rcases ok with ⟨w, _⟩ | ⟨w, _⟩ | sus
  · exact (w.1.ne beat.symm).elim
  · exact (w.1.ne beat.symm).elim
  · exact sus.1

def Timely (p : Option Slice) (s : Slice) (n : Option Slice) :=
  ∀ l r u, p = some l → n = some r → pitches s = some u → ¬ Stable u.1 u.2 →
    s.start = s.cf.start → Preparation l s r

def Covered (p : Option Slice) (s : Slice) (n : Option Slice) :=
  ∀ u, pitches s = some u → Stable u.1 u.2 ∨
    ∃ l r v w, p = some l ∧ n = some r ∧ pitches l = some v ∧ pitches r = some w ∧
      Treatment l s r v.1 v.2 u.2 w.1 w.2

theorem covered_iff (p : Option Slice) (s : Slice) (n : Option Slice) :
    Covered p s n ↔ Licensed .fifth p s n ∧ Timely p s n := by
  constructor
  · intro h
    constructor
    · intro u hu
      rcases h u hu with stable | ⟨l, r, v, w, hl, hr, hv, hw, ok⟩
      · exact .inl stable
      · exact .inr ⟨l, hl, r, hr, v, hv, w, hw, (treatment_iff.mp ok).1⟩
    · rintro l r u rfl rfl hu dis beat
      obtain ⟨l, r, _, _, hl, hr, _, _, ok⟩ := (h u hu).resolve_left dis
      cases hl
      cases hr
      exact (treatment_iff.mp ok).2 beat
  · rintro ⟨old, timed⟩ u hu
    by_cases stable : Stable u.1 u.2
    · exact .inl stable
    obtain ⟨l, hl, r, hr, v, hv, w, hw, ok⟩ := (old u hu).resolve_left stable
    exact .inr ⟨l, r, v, w, hl, hr, hv, hw,
      treatment_iff.mpr ⟨ok, timed l r u hl hr hu stable⟩⟩

def durationTest (p : Option Slice) (s : Slice) (n : Option Slice) : Bool :=
  match p, n, pitches s with
  | some l, some r, some (a, b) =>
    !consonant a b && decide (s.start = s.cf.start) && !decide (Preparation l s r)
  | _, _, _ => false

theorem durationTest_iff (p : Option Slice) (s : Slice) (n : Option Slice) :
    durationTest p s n = false ↔ Timely p s n := by
  obtain _ | l := p
  · simp [durationTest, Timely]
  obtain _ | r := n
  · simp [durationTest, Timely]
  rcases hs : pitches s with _ | ⟨a, b⟩
  · simp [durationTest, Timely, hs]
  simp [durationTest, Timely, hs, Bool.eq_false_iff, consonant_iff, and_imp, Preparation]

def faults (x : CounterpointInput) := contextChecks x.slices durationTest

def rules : CounterpointRuleSet :=
  ⟨⟨"suspension-duration", .hard, faults⟩ :: (speciesRules .fifth).rules⟩

theorem valid_iff (cf cp : Voice) : ValidCounterpoint rules cf cp ↔
    ValidCounterpoint (speciesRules .fifth) cf cp ∧
      ∀ l c r, (CounterpointInput.ofVoices cf cp).slices = l ++ c :: r →
        Covered l.getLast? c r.head? := by
  have gate : ValidCounterpoint rules cf cp ↔ ValidCounterpoint (speciesRules .fifth) cf cp ∧
      faults (CounterpointInput.ofVoices cf cp) = [] := by
    cases h : faults (CounterpointInput.ofVoices cf cp) <;>
      simp [rules, ValidCounterpoint, CounterpointRuleSet.inspect, h]
  rw [gate, faults, contextChecks_iff]
  refine and_congr_right fun old ↦ ?_
  have ok := ((Species.valid_iff _ _ _).mp old).2.2.2.2.2
  constructor
  · intro check l c r h
    exact (covered_iff _ _ _).mpr ⟨ok l c r h, (durationTest_iff _ _ _).mp (check l c r h)⟩
  · intro check l c r h
    exact (durationTest_iff _ _ _).mpr ((covered_iff _ _ _).mp (check l c r h)).2

theorem refines {cf cp : Voice} (h : ValidCounterpoint rules cf cp) :
    ValidCounterpoint (speciesRules .fifth) cf cp := ((valid_iff _ _).mp h).1

open Example

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem held_vs_struck : surface (actual held) = surface (actual struck) ∧
    ValidCounterpoint rules cantus held ∧ ¬ ValidCounterpoint rules cantus struck ∧
    dissonances .fifth (actual struck) = [⟨2, some 1, some 2⟩] := by
  refine ⟨suspension.1, ?_, ?_, ?_⟩ <;> decide +kernel

private def bars : Voice := ⟨[.note c4 4, .note ⟨.G, 0, 4⟩ 4, .note c4 4]⟩

private def onTime : Voice := ⟨[.rest 3, .note c5 2, .note ⟨.B, 0, 4⟩ 3, .note c5 4]⟩

private def late : Voice := ⟨[.rest 3, .note c5 4, .note ⟨.B, 0, 4⟩ 1, .note c5 4]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem resolution_time :
    ValidCounterpoint rules bars onTime ∧ ValidCounterpoint (speciesRules .fifth) bars late ∧
    ¬ ValidCounterpoint rules bars late ∧
    faults (CounterpointInput.ofVoices bars late) = [⟨4, some 1, some 1⟩] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem strict : ∃ cf cp, ValidCounterpoint (speciesRules .fifth) cf cp ∧
    ¬ ValidCounterpoint rules cf cp :=
  ⟨bars, late, resolution_time.2.1, resolution_time.2.2.1⟩

set_option maxRecDepth 4096 in
theorem weak_passing : ValidCounterpoint rules ⟨[.note c4 4, .note ⟨.E, 0, 4⟩ 4]⟩
    ⟨[.note c5 2, .note d5 2, .note ⟨.E, 0, 5⟩ 4]⟩ := by decide +kernel

set_option maxRecDepth 4096 in
theorem weak_neighbor : ValidCounterpoint rules ⟨[.note c4 4, .note c4 4]⟩
    ⟨[.note c5 1, .note d5 1, .note c5 2, .note c5 4]⟩ := by decide +kernel

end Musiclib.Syntax.Counterpoint.Species.FifthSpeciesDuration
