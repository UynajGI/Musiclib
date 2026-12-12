import Syntax.Analysis.MusicalTime
import Syntax.Analysis.Semiotics

namespace Musiclib.Syntax.Analysis.Narrative
open Musiclib.Core Musiclib.Syntax.Analysis.Semiotics Musiclib.Syntax.Analysis.MusicalTime

structure Observation where
  offset : ℕ
  pulse : ℕ
  fragment : Voice

abbrev Observed (piece : Voice) (step : Duration) (o : Observation) :=
  0 < step ∧ o.fragment.events ≠ [] ∧
  (piece.events.drop o.offset).take o.fragment.events.length = o.fragment.events ∧
  Voice.elapsed (piece.events.take o.offset) = o.pulse * step

structure Reading where
  referent : String
  story : ℕ
  sense : Sense
  code : Convention

abbrev Supported (o : Observation) (r : Option Reading) :=
  match r with
  | none => True
  | some a => a.referent ≠ "" ∧ Interprets a.code o.fragment a.sense

structure Episode where
  offset : ℕ
  pulse : ℕ
  story : ℕ
  referent : String
  fragment : Voice
  sense : Sense

abbrev Located (piece : Voice) (step : Duration) (code : Convention) (e : Episode) :=
  0 < step ∧ e.referent ≠ "" ∧ e.fragment.events ≠ [] ∧
  (piece.events.drop e.offset).take e.fragment.events.length = e.fragment.events ∧
  Voice.elapsed (piece.events.take e.offset) = e.pulse * step ∧
  Interprets code e.fragment e.sense

abbrev Flashback (piece : Voice) (step : Duration) (c d : Convention) (a b : Episode) :=
  Located piece step c a ∧ Located piece step d b ∧ a.referent = b.referent ∧
    a.fragment = b.fragment ∧ a.sense ≠ b.sense ∧ a.pulse < b.pulse ∧ b.story < a.story

theorem reversed_order {piece : Voice} {step : Duration} {c d : Convention} {a b : Episode}
    (h : Flashback piece step c d a b) :
    ¬ ∃ f : ℕ → ℕ, Monotone f ∧ f a.pulse = a.story ∧ f b.pulse = b.story := by
  rintro ⟨f,hf,ha,hb⟩
  obtain ⟨_,_,_,_,_,forward,back⟩ := h
  have ordered := hf forward.le
  rw [ha,hb] at ordered
  exact (not_le.mpr back) ordered

theorem dual_reading {piece : Voice} {step : Duration} {c d : Convention} {a b : Episode}
    (h : Flashback piece step c d a b) :
    Interprets (c ++ d) a.fragment a.sense ∧ Interprets (c ++ d) a.fragment b.sense := by
  obtain ⟨ha,hb,_,same,_,_,_⟩ := h
  refine ⟨extend_convention (fun _ hi ↦ List.mem_append_left _ hi) ha.2.2.2.2.2,?_⟩
  rw [same]
  exact extend_convention (fun _ hi ↦ List.mem_append_right _ hi) hb.2.2.2.2.2

structure Layer where
  voice : Voice
  stride : ℕ
  period : ℕ
  samples : ℕ
  deriving DecidableEq

abbrev Layer.Fits (s : Score) (step : Duration) (horizon : ℕ) (l : Layer) :=
  l.voice ∈ s.voices ∧ 0 < l.stride ∧ l.stride * l.samples = horizon ∧
    Cyclic l.voice (l.stride * step) l.period l.samples

def Layer.span (l : Layer) := l.stride * l.period

def common : List Layer → ℕ
  | [] => 1
  | l :: ls => Nat.lcm l.span (common ls)

theorem all_return_iff (ls : List Layer) (k : ℕ) :
    (∀ l ∈ ls, PhaseReturn l.span k) ↔ common ls ∣ k := by
  induction ls with
  | nil => simp [common]
  | cons l ls ih =>
    rw [List.forall_mem_cons,ih,return_iff,common]
    exact ⟨fun h ↦ Nat.lcm_dvd h.1 h.2,fun h ↦
      ⟨(Nat.dvd_lcm_left _ _).trans h,(Nat.dvd_lcm_right _ _).trans h⟩⟩

theorem aligned_sample {s : Score} {step : Duration} {horizon k n : ℕ} {ls : List Layer}
    (valid : ∀ l ∈ ls, l.Fits s step horizon) (aligned : common ls ∣ k)
    {l : Layer} (mem : l ∈ ls) (bound : l.stride * n + k < horizon) :
    ∃ m, l.stride * m = l.stride * n + k ∧
      atPulse l.voice (l.stride * step) m = atPulse l.voice (l.stride * step) n := by
  obtain ⟨_,_,extent,cycles⟩ := valid l mem
  obtain ⟨j,hj⟩ := (return_iff _ _).mp ((all_return_iff _ _).mpr aligned l mem)
  change k = l.stride * l.period * j at hj
  have eq : l.stride * (n + l.period * j) = l.stride * n + k := by
    rw [Nat.mul_add,← Nat.mul_assoc,hj]
  have limit : n + l.period * j < l.samples := by
    apply lt_of_not_ge
    intro bad
    have contra := Nat.mul_le_mul_left l.stride bad
    rw [eq,extent] at contra
    exact (not_le.mpr bound) contra
  exact ⟨_,eq,sample_return cycles ((return_iff _ _).mpr ⟨j,rfl⟩) limit⟩

abbrev ReturnScene (s : Score) (piece : Voice) (step : Duration) (horizon : ℕ)
    (ls : List Layer) (c d : Convention) (a b : Episode) :=
  Flashback piece step c d a b ∧ piece ∈ s.voices ∧ b.pulse < horizon ∧
    2 ≤ ls.length ∧ (ls.map Layer.voice).Nodup ∧ (∀ l ∈ ls, l.Fits s step horizon) ∧
    common ls ∣ b.pulse - a.pulse

namespace Example

private def call := Semiotics.Example.call
private def theme : Voice := ⟨call.events ++ call.events⟩
private def opening : Episode := ⟨0,0,10,"队伍",call,.announcement⟩
private def recall : Episode := ⟨3,4,2,"队伍",call,.procession⟩
private def trumpet := Semiotics.Example.trumpet
private def parade := Semiotics.Example.parade
private def slow : Voice :=
  ⟨[.note ⟨.G,0,3⟩ 2,.note ⟨.A,0,3⟩ 2,.note ⟨.G,0,3⟩ 2,.note ⟨.A,0,3⟩ 2]⟩
private def fast := MusicalTime.Example.two
private def score : Score := ⟨[theme,fast,slow]⟩
private def layers : List Layer := [⟨theme,1,4,8⟩,⟨fast,1,2,8⟩,⟨slow,2,2,4⟩]

private def seen : Observation := ⟨3,4,call⟩

theorem two_readings : Observed theme 1 seen ∧
    Supported seen (some ⟨"队伍",2,.announcement,trumpet⟩) ∧
    Supported seen (some ⟨"队伍",2,.procession,parade⟩) ∧ Supported seen none ∧
    ¬ Observed theme 1 { seen with offset := 2 } ∧
    ¬ Supported seen (some ⟨"队伍",2,.procession,trumpet⟩) := by
  unfold Supported
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem three_layers : ReturnScene score theme 1 8 layers trumpet parade opening recall := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem displaced :
    ¬ Flashback theme 1 trumpet parade opening { recall with pulse := 3 } ∧
    ¬ Flashback theme 1 trumpet parade opening { recall with story := 12 } ∧
    ¬ Flashback theme 1 trumpet trumpet opening recall ∧
    ¬ Layer.Fits score 1 8 ⟨slow,1,2,8⟩ ∧ ¬ common layers ∣ 2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Example
end Musiclib.Syntax.Analysis.Narrative
