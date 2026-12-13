import Syntax.Polyphony.Combination
import Syntax.FiniteSynthesis
import Mathlib.Data.List.Forall2

namespace Musiclib.Syntax.Polyphony.Entries
open Musiclib.Core Musiclib.Meter Musiclib.Syntax.Fugue FiniteSynthesis

def positions (s : Score) : List Entry :=
  (List.range s.voices.length).flatMap fun i ↦
    (List.range ((Entry.mk i 0).events s).length).map (Entry.mk i)

theorem mem_positions (s : Score) (e : Entry) : e ∈ positions s ↔
    e.voice < s.voices.length ∧ e.offset < (e.events s).length := by
  simp only [positions, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨e.voice, hi, e.offset, hj, rfl⟩

def occurrences (s : Score) (t : Subject) := (positions s).filter fun e ↦ decide (e.matches s t)

theorem mem_occurrences (s : Score) (t : Subject) (e : Entry) :
    e ∈ occurrences s t ↔ e.matches s t := by
  rw [occurrences, List.mem_filter, mem_positions, decide_eq_true_eq]
  exact ⟨And.right, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

theorem at_split {s : Score} {t : Subject} {e : Entry} (l r : List Event)
    (hne : 0 < t.length) (hv : e.voice < s.voices.length) (ho : e.offset = l.length)
    (hs : e.events s = l ++ ((realize t).events ++ r)) :
    e ∈ occurrences s t ∧ e.onset s = Voice.elapsed l := by
  have len : (realize t).events.length = t.length := by simp [realize]
  rw [mem_occurrences, Entry.matches, Entry.onset, hs, ho, List.drop_left, List.take_left]
  refine ⟨⟨hv, ?_, ?_⟩, rfl⟩
  · simp only [List.length_append, len]
    omega
  · rw [← len, List.take_left]

def placements (s : Score) (ts : List Subject) (joint : List Entry → Bool) :=
  (selections (ts.map (occurrences s))).filter joint

theorem selections_iff (s : Score) (ts : List Subject) (es : List Entry) :
    es ∈ selections (ts.map (occurrences s)) ↔
    List.Forall₂ (fun t e ↦ Entry.matches e s t) ts es := by
  induction ts generalizing es with
  | nil => simp [selections, List.forall₂_nil_left_iff]
  | cons t ts ih =>
    simp only [List.map_cons, selections, List.mem_flatMap, List.mem_map, mem_occurrences, ih]
    constructor
    · rintro ⟨e, he, tail, rest, rfl⟩
      exact .cons he rest
    · intro h
      cases h with
      | cons he rest => exact ⟨_, he, _, rest, rfl⟩

theorem mem_placements (s : Score) (ts : List Subject) (joint : List Entry → Bool)
    (es : List Entry) : es ∈ placements s ts joint ↔
    List.Forall₂ (fun t e ↦ Entry.matches e s t) ts es ∧ joint es = true := by
  rw [placements, List.mem_filter, selections_iff]

theorem exposition_entries {R : FugueRuleSet} {e : Exposition} {s : Score}
    (h : Accepts R e s) :
    (⟨0, 0⟩ : Entry) ∈ occurrences s e.subject ∧
    (⟨0, e.subject.length⟩ : Entry) ∈ occurrences s e.countersubject ∧
    (⟨1, 1⟩ : Entry) ∈ occurrences s (answer e.tonic e.kind e.subject) ∧
    (Entry.mk 0 e.subject.length).onset s = (Entry.mk 1 1).onset s := by
  obtain ⟨rfl, hn, _, _, _, _, rhythm, _⟩ := h
  have hc : e.countersubject.length = e.subject.length := by
    simpa using congrArg List.length rhythm
  have ha : (answer e.tonic e.kind e.subject).length = e.subject.length := by
    simp [answer, remapPitch]
  have first := at_split (s := e.score) (e := ⟨0, 0⟩) (t := e.subject) []
    (realize e.countersubject).events hn (by exact Nat.zero_lt_succ 1) rfl rfl
  have counter := at_split (s := e.score) (e := ⟨0, e.subject.length⟩)
    (realize e.subject).events [] (t := e.countersubject) (by rw [hc]; exact hn)
    (Nat.zero_lt_succ 1) (by simp [realize]) (by simp [Entry.events, Exposition.score])
  have reply := at_split (s := e.score) (e := ⟨1, 1⟩) [.rest (elapsed e.subject)] []
    (t := answer e.tonic e.kind e.subject) (by rw [ha]; exact hn) (Nat.lt_succ_self 1) rfl
    (by simp [Entry.events, Exposition.score, elapsed])
  refine ⟨first.1, counter.1, reply.1, ?_⟩
  rw [counter.2, reply.2]
  simp [Voice.elapsed, Event.duration, elapsed]

def overlap (s : Score) (t : Subject) : List Entry → Bool
  | [a, b] => decide (Stretto t a.voice b.voice (a.onset s) (b.onset s))
  | _ => false

theorem stretto_iff (c : StrettoCertificate) (s : Score) (t : Subject) (k : PitchClass12)
    (a : Answer) : c.Valid s t k a ↔ t ≠ [] ∧ (∀ p ∈ t, 0 < p.2) ∧
    [c.subject, c.reply] ∈ placements s [t, answer k a t] (overlap s t) := by
  simp only [StrettoCertificate.Valid, mem_placements, List.forall₂_cons,
    List.forall₂_nil_left_iff, overlap, decide_eq_true_eq, eq_self, and_true, and_assoc]

abbrev Presented (s : Score) (k : PitchClass12) (p : Presentation) :=
  Theme p.subject ∧ (p.subject.head?.map fun a ↦ a.1.pitchClass) = some k ∧
  p.lead.voice ≠ p.reply.voice ∧ p.lead ∈ occurrences s p.subject ∧
  p.reply ∈ occurrences s (answer k p.kind p.subject) ∧
  p.lead.onset s + elapsed p.subject ≤ p.reply.onset s

theorem presentation_iff (s : Score) (k : PitchClass12) (p : Presentation) :
    p.Valid s k ↔ Presented s k p := by
  simp only [Presented, mem_occurrences, Presentation.Valid]

abbrev Sequential (s : Score) (ep : Episode) :=
  2 ≤ ep.length ∧ ep.length < ep.source.length ∧ ep.first.interval ≠ ep.nextEntry.interval ∧
  ep.first.entry.voice = ep.nextEntry.entry.voice ∧
  ep.first.entry ∈ occurrences s (transpose ep.first.interval (ep.source.take ep.length)) ∧
  ep.nextEntry.entry ∈ occurrences s (transpose ep.nextEntry.interval (ep.source.take ep.length)) ∧
  ep.first.entry.onset s + elapsed (ep.source.take ep.length) = ep.nextEntry.entry.onset s

theorem episode_iff (s : Score) (ep : Episode) : ep.Valid s ↔ Sequential s ep := by
  simp only [Sequential, mem_occurrences, Episode.Valid]

theorem multiple_iff (m : Plan) (s : Score) (k : PitchClass12) (rs : List ReturnEntry)
    (ep : Episode) (joint : Duration) : multiple m s k rs ep joint = true ↔
    2 ≤ rs.length ∧ (rs.map fun r ↦ shape r.presentation.subject).Nodup ∧
    (rs.map fun r ↦ r.reprise.entry.voice).Nodup ∧
    (∃ r ∈ rs, r.presentation.subject = ep.source) ∧ Sequential s ep ∧ ep.endTime s ≤ joint ∧
    (∀ ab ∈ rs.zip rs.tail, ab.1.presentation.finish s ≤ ab.2.presentation.lead.onset s) ∧
    (∀ r ∈ rs, Presented s k r.presentation ∧ r.presentation.finish s ≤ ep.first.entry.onset s ∧
      r.reprise.entry.onset s = joint ∧
      r.reprise.entry ∈ occurrences s (transpose r.reprise.interval r.presentation.subject)) ∧
    Free m s := by
  simp only [multiple, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    beq_iff_eq, episode_iff, presentation_iff, mem_occurrences, and_assoc]

def distinctVoices (es : List Entry) : Bool := decide (es.map Entry.voice).Nodup

theorem solo_conflict :
    let s : Score := ⟨[realize theme]⟩
    (⟨0, 0⟩ : Entry) ∈ occurrences s theme ∧ placements s [theme, theme] distinctVoices = [] := by
  dsimp only
  refine ⟨(mem_occurrences _ _ _).mpr (by decide +kernel), ?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro es h
  obtain ⟨ok, joint⟩ := (mem_placements _ _ _ _).mp h
  cases ok with
  | cons a rest =>
    cases rest with
    | cons b empty =>
      rw [List.forall₂_nil_left_iff] at empty
      subst_vars
      have h₁ := a.1
      have h₂ := b.1
      change _ < 1 at h₁ h₂
      simp only [distinctVoices, decide_eq_true_eq, List.map_cons, List.map_nil,
        List.nodup_cons, List.mem_singleton] at joint
      exact joint.1 (by omega)

end Musiclib.Syntax.Polyphony.Entries
