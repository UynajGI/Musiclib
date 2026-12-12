import Syntax.Polyphony.DoubleFugue

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Meter Musiclib.Syntax.Fugue

structure ReturnEntry where
  presentation : Presentation
  reprise : Follower

structure Episode where
  source : Subject
  length : ℕ
  first : Follower
  nextEntry : Follower

def Episode.endTime (e : Episode) (s : Score) : Duration :=
  e.nextEntry.entry.onset s + elapsed (e.source.take e.length)

abbrev Episode.Valid (e : Episode) (s : Score) :=
  2 ≤ e.length ∧ e.length < e.source.length ∧ e.first.interval ≠ e.nextEntry.interval ∧
  e.first.entry.voice = e.nextEntry.entry.voice ∧
  e.first.entry.matches s (transpose e.first.interval (e.source.take e.length)) ∧
  e.nextEntry.entry.matches s (transpose e.nextEntry.interval (e.source.take e.length)) ∧
  e.first.entry.onset s + elapsed (e.source.take e.length) = e.nextEntry.entry.onset s

def multiple (m : Plan) (s : Score) (k : PitchClass12) (rs : List ReturnEntry)
    (ep : Episode) (joint : Duration) : Bool :=
  decide (2 ≤ rs.length) && decide ((rs.map fun r ↦ shape r.presentation.subject).Nodup) &&
  decide ((rs.map fun r ↦ r.reprise.entry.voice).Nodup) &&
  rs.any (fun r ↦ r.presentation.subject == ep.source) && decide (ep.Valid s) &&
  decide (ep.endTime s ≤ joint) &&
  (rs.zip rs.tail).all (fun ab ↦ decide (ab.1.presentation.finish s ≤
    ab.2.presentation.lead.onset s)) &&
  rs.all (fun r ↦ decide (r.presentation.Valid s k) &&
    decide (r.presentation.finish s ≤ ep.first.entry.onset s) && r.reprise.entry.onset s == joint &&
    decide (r.reprise.entry.matches s (transpose r.reprise.interval r.presentation.subject))) &&
  decide (Free m s)

theorem full_pair {m : Plan} {s : Score} {k : PitchClass12} {rs : List ReturnEntry}
    {ep : Episode} {joint : Duration} (h : multiple m s k rs ep joint = true)
    {i j : ℕ} (hij : i < j) (hj : j < s.voices.length) : PairValid (frames m s) i j := by
  have hf : Free m s := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  exact (hf.2.2 i (List.mem_range.mpr (hij.trans hj))).2 j (List.mem_range.mpr hj) hij

def liftLine (i : Interval) (v : Voice) : Voice :=
  ⟨v.events.map fun e ↦ match e with
    | .note p d => .note (i.applyTo p) d
    | .rest d => .rest d⟩

def exchange (s : Score) (high low : ℕ) (k : Inversion) : Score :=
  let i : Interval := ⟨match k with | .octave => 7 | .tenth => 9 | .twelfth => 11,k.size⟩
  ⟨s.voices.zipIdx.map fun x ↦ if x.2 = high then liftLine i (s.voices[low]?.getD ⟨[]⟩)
    else if x.2 = low then s.voices[high]?.getD ⟨[]⟩ else x.1⟩

def orderedPair (m : Plan) (s : Score) (i j : ℕ) : Bool :=
  let ds := (frames m s).filterMap fun f ↦ f.dyad i j
  !ds.isEmpty && ds.all (fun d ↦ decide (d.other.pitch.chromatic ≤ d.line.pitch.chromatic))

def invertibleScore (m : Plan) (s : Score) (high low : ℕ) (k : Inversion) : Bool :=
  let t := exchange s high low k
  high != low && orderedPair m s high low && orderedPair m t high low &&
    decide (Free m s) && decide (Free m t)

namespace Combination
open DoubleFugue.Example

private def episode : Episode :=
  ⟨theme,2,⟨⟨0,8⟩,⟨0,0⟩⟩,⟨⟨0,10⟩,⟨1,2⟩⟩⟩

private def returnPlan : List ReturnEntry :=
  [⟨design.first,⟨⟨0,12⟩,⟨0,0⟩⟩⟩,⟨design.second,⟨⟨1,9⟩,⟨0,0⟩⟩⟩]

private def withEpisode : Score :=
  let insert := fun (i : ℕ) (es : List Event) ↦
    let xs := (good.voices[i]?.getD ⟨[]⟩).events
    (⟨xs.take 8 ++ es ++ xs.drop 8⟩ : Voice)
  ⟨[insert 0 [.note ⟨.C,0,4⟩ 1,.note ⟨.E,0,4⟩ 1,.note ⟨.D,0,4⟩ 1,.note ⟨.F,1,4⟩ 1],
    insert 1 [.rest 4]]⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
theorem episode_reprise :
    let m : Plan := ⟨[full triple,full triple,full triple,full triple,full common,full triple]⟩
    multiple m withEpisode 0 returnPlan episode 16 = true ∧
    multiple m withEpisode 0 returnPlan episode 15 = false := by decide +kernel

theorem thirds_and_fifths :
    let scoreAt := fun (l : Letter) ↦
      (⟨[⟨[.note ⟨l,0,4⟩ 4]⟩,⟨[.note ⟨.C,0,4⟩ 4]⟩]⟩ : Score)
    let m : Plan := ⟨[full common]⟩
    invertibleScore m (scoreAt .E) 0 1 .octave = true ∧
    invertibleScore m (scoreAt .G) 0 1 .octave = false := by decide +kernel

end Combination
end Musiclib.Syntax.Polyphony
