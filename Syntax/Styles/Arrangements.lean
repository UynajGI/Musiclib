import Syntax.Styles.Blues
import Syntax.Styles.Pop
import Syntax.Styles.Rock
import Syntax.Styles.Electronic

namespace Musiclib.Syntax.Styles
open Musiclib.Core Musiclib.Syntax.Fugue

namespace Blues
open Musiclib.Syntax.Jazz

abbrev Answer (bars : List Chord) (start : ℕ) (e : Exchange) :=
  e.entry = 8 ∧ ∃ n ∈ e.reply.head?.toList, ∃ c ∈ bars[start + 2]?.toList,
    n.1.pitchClass ∈ dominant c.root

abbrev Chorus (home : PC) (v : Changes) (bars : List Chord) (a b c : Exchange) :=
  Twelve home v bars ∧ AAB 16 a b c ∧ (∃ n ∈ a.call, BlueDegree home n.1.pitchClass) ∧
  Answer bars 0 a ∧ Answer bars 4 b ∧ Answer bars 8 c

theorem chorus_form {home : PC} {v w : Changes} {bars : List Chord} {a b c : Exchange}
    (h : Chorus home v bars a b c) (k : Twelve home w bars) :
    v = w ∧ ∀ e ∈ [a,b,c],
      Voice.elapsed ((realize e.call).events ++ (realize e.reply).events) ≤ 16 := by
  refine ⟨unique_changes h.1 k, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact response_fits h.2.1.1
  · exact response_fits h.2.1.2.1
  · exact response_fits h.2.1.2.2.1

private def harmony : List Chord :=
  ([0,5,0,0,5,5,0,0,7,5,0,7] : List PC).map fun r ↦ ⟨r,.dominant7⟩

private def first : Exchange :=
  ⟨0,1,[(⟨.E,-1,4⟩,4),(⟨.C,0,4⟩,4)],[(⟨.G,0,3⟩,4),(⟨.C,0,4⟩,4)],8⟩

private def lastLine : Exchange := { first with call := [(⟨.B,-1,4⟩,6)] }

theorem third_bar_entry : Chorus 0 ⟨true,true⟩ harmony first first lastLine ∧
    ¬ Chorus 0 ⟨true,true⟩ harmony first first { lastLine with reply := [(⟨.D,0,4⟩,8)] } ∧
    ¬ Chorus 0 ⟨true,true⟩ harmony first first { lastLine with entry := 7 } := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Blues

namespace Pop

def Triad.tones : Triad → List PitchClass12
  | .major r => [r, r + 4, r + 7]
  | .minor r => [r, r + 3, r + 7]

abbrev FitsBar (chord : Triad) (line : Subject) :=
  Voice.elapsed (realize line).events = 4 ∧ (∀ n ∈ line, 0 < n.2) ∧
    ∃ n ∈ line.head?.toList, n.1.pitchClass ∈ chord.tones

abbrev Accompanied (home : PitchClass12) (copies : ℕ) (unit bars : List Triad)
    (parts : List Subject) (hook : Subject) (offset : ℕ) (s : Section) :=
  Loop home copies unit bars ∧ Hook hook offset s ∧ parts.flatten = s.tune ∧
    parts.length = bars.length ∧ ∀ p ∈ bars.zip parts, FitsBar p.1 p.2

theorem complete_bars {home : PitchClass12} {copies offset : ℕ} {unit bars : List Triad}
    {parts : List Subject} {hook : Subject} {s : Section}
    (h : Accompanied home copies unit bars parts hook offset s) :
    parts.length = copies * 4 ∧ ∀ p ∈ bars.zip parts,
      Voice.elapsed (realize p.2).events = 4 :=
  ⟨h.2.2.2.1.trans (loop_bars h.1),fun p hp ↦ (h.2.2.2.2 p hp).1⟩

private def chords : List Triad := [.major 0,.major 7,.minor 9,.major 5]
private def refrain : Subject := [(⟨.E,0,4⟩,3),(⟨.D,0,4⟩,1)]
private def lines : List Subject :=
  [refrain,[(⟨.D,0,4⟩,4)],[(⟨.C,0,4⟩,4)],[(⟨.A,0,3⟩,4)]]

theorem downbeats :
    let twice := lines ++ lines
    let s : Section := ⟨twice.flatten,["春"],2,3⟩
    Accompanied 0 2 chords (chords ++ chords) twice refrain 0 s ∧
    ¬ Accompanied 0 2 chords (chords ++ chords) twice refrain 1 s ∧
    ¬ FitsBar (.major 7) refrain ∧ ¬ FitsBar (.major 0) [(⟨.E,0,4⟩,3)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Pop

namespace Rock
open Electronic

abbrev Displaced (g : Guitar) (copies : ℕ) (unit trace : List Stroke) (kit : List Drums) :=
  Riff g copies unit trace ∧ 0 < (groups unit).sum ∧ ¬ 8 ∣ (groups unit).sum ∧
  (groups trace).sum = 8 * kit.length ∧ ∀ bar ∈ kit, Backbeat bar ∧ 0 ∈ bar.kick

theorem common_boundary {g : Guitar} {copies : ℕ} {unit trace : List Stroke} {kit : List Drums}
    (h : Displaced g copies unit trace kit) : Nat.lcm 8 (groups unit).sum ∣ (groups trace).sum := by
  apply Nat.lcm_dvd
  · exact ⟨kit.length,h.2.2.2.1⟩
  · exact ⟨copies,(riff_duration h.1).trans (Nat.mul_comm _ _)⟩

private def riffUnit : List Stroke :=
  [⟨⟨⟨0,0⟩,⟨1,2⟩,none⟩,3⟩,⟨⟨⟨0,3⟩,⟨1,5⟩,none⟩,3⟩]
private def back : Drums := ⟨[0,8],[4,12],[0,2,4,6,8,10,12,14]⟩

theorem six_against_eight :
    let trace := (List.replicate 4 riffUnit).flatten
    Displaced standard 4 riffUnit trace [back,back,back] ∧
    ¬ Displaced standard 4 riffUnit trace [back,back] ∧
    ¬ Displaced standard 4 riffUnit trace [back,{ back with snare := [0,8] },back] ∧
    ¬ Displaced dropD 4 riffUnit trace [back,back,back] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Rock

namespace Electronic

def gain (floor recovery : ℕ) (d : Drums) (t : Step) : ℕ :=
  let active := d.kick.filter fun k ↦ decide (k ≤ t)
  match active.getLast? with
  | none => 100
  | some k => min 100 (floor + recovery * (t.val - k.val))

abbrev Duck (floor recovery : ℕ) (d : Drums) (levels : List ℕ) :=
  floor < 100 ∧ 0 < recovery ∧ d.kick.Pairwise (· < ·) ∧
    levels = (List.finRange 16).map (gain floor recovery d)

theorem ceiling {floor recovery : ℕ} {d : Drums} {levels : List ℕ}
    (h : Duck floor recovery d levels) : ∀ x ∈ levels, x ≤ 100 := by
  intro x hx
  rw [h.2.2.2] at hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  simp only [gain]
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem kick_and_release :
    let d : Drums := ⟨[0,4,8,12],[4,12],[2,6,10,14]⟩
    let levels := (List.replicate 4 [40,65,90,100]).flatten
    Floor [2,6,10,14] d ∧ Duck 40 25 d levels ∧ ¬ Duck 40 20 d levels ∧
      ¬ Duck 40 25 { d with kick := [0,4,12] } levels := by decide +kernel

end Electronic
end Musiclib.Syntax.Styles
