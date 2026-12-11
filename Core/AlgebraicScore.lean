import Core.ScoreTree

/-! # Algebraic scores with nonnegative lengths and track-preserving sequential composition -/

namespace Musiclib.Core.Algebraic

/-- A score over pitches `P`, measured in nonnegative rational quarter notes. -/
abbrev Score (P : Type*) := ScoreTree P Duration

namespace Score

/-- Insert silence only if the previous events end before the requested entry time. -/
def padTo (t : Duration) (v : Voice) : Voice :=
  let gap := t - Voice.elapsed v.events
  if gap = 0 then v else ⟨v.events ++ [.rest gap]⟩

theorem elapsed_padTo {t : Duration} {v : Voice} (h : Voice.elapsed v.events ≤ t) :
    Voice.elapsed (padTo t v).events = t := by
  unfold padTo
  dsimp only
  split
  next z => exact le_antisymm h (tsub_eq_zero_iff_le.mp z)
  next =>
    rw [Voice.elapsed_append]
    simpa [Voice.elapsed,Event.duration] using add_tsub_cancel_of_le h

/-- Match lanes by position. A new right-hand lane starts after a rest of `t` beats.
An unmatched left-hand lane has no following events. -/
def splice (t : Duration) : List Voice → List Voice → List Voice
  | vs, [] => vs
  | [], w :: ws => ⟨(padTo t ⟨[]⟩).events ++ w.events⟩ :: splice t [] ws
  | v :: vs, w :: ws => ⟨(padTo t v).events ++ w.events⟩ :: splice t vs ws

theorem length_splice (t : Duration) (a b : List Voice) : (splice t a b).length = max a.length b.length := by
  induction b generalizing a with
  | nil => simp [splice]
  | cons w ws ih => cases a <;> simp [splice,ih,Nat.succ_max_succ]

end Score

namespace Trackwise
open Musiclib.Core.Algebraic.Score (padTo elapsed_padTo splice length_splice)
variable {P D : Type*}

/-- Elapsed time for a tree with custom length labels. -/
def duration (length : D → Duration) : ScoreTree P D → Duration
  | .rest d | .note _ d => length d
  | .seq a b => duration length a + duration length b
  | .par a b => max (duration length a) (duration length b)

/-- Parallel subtrees share an onset. Sequential subtrees share track numbers and join
at the end of the longest left track. Zero-duration notes and rests are retained. -/
def interpret (pitch : P → SpelledPitch) (length : D → Duration) : ScoreTree P D → Musiclib.Core.Score
  | .rest d => ⟨[⟨[.rest (length d)]⟩]⟩
  | .note p d => ⟨[⟨[.note (pitch p) (length d)]⟩]⟩
  | .seq a b => ⟨splice (duration length a) (interpret pitch length a).voices (interpret pitch length b).voices⟩
  | .par a b => ⟨(interpret pitch length a).voices ++ (interpret pitch length b).voices⟩

private abbrev extent (vs : List Voice) := Musiclib.Core.Score.duration ⟨vs⟩
private theorem extent_cons (v : Voice) (vs : List Voice) : extent (v::vs) = max (Voice.elapsed v.events) (extent vs) := rfl
private theorem extent_append (vs ws : List Voice) : extent (vs++ws) = max (extent vs) (extent ws) := by
  induction vs with
  | nil => simp [extent]
  | cons v vs ih => rw [List.cons_append,extent_cons,extent_cons,ih,max_assoc]

private theorem extent_splice (t : Duration) (a b : List Voice) (ha : extent a ≤ t) (hb : b ≠ []) :
    extent (splice t a b) = t + extent b := by
  induction b generalizing a with
  | nil => contradiction
  | cons w ws ih =>
    have aux (v : Voice) (vs : List Voice) (hv : Voice.elapsed v.events ≤ t) (hvs : extent vs ≤ t) :
        extent (⟨(padTo t v).events ++ w.events⟩ :: splice t vs ws) = t + extent (w::ws) := by
      simp only [extent_cons, Voice.elapsed_append,elapsed_padTo hv]
      cases ws with
      | nil =>
        simp only [splice,extent,Musiclib.Core.Score.duration_empty,max_eq_left zero_le]
        exact max_eq_left (le_trans hvs (le_add_of_nonneg_right zero_le))
      | cons z zs => rw [ih vs hvs (by simp),max_add_add_left]
    cases a with
    | nil => exact aux ⟨[]⟩ [] zero_le ha
    | cons v vs => exact aux v vs ((le_max_left ..).trans ha) ((le_max_right ..).trans ha)

private theorem voices_nonempty (pitch : P → SpelledPitch) (length : D → Duration) (s : ScoreTree P D) :
    (interpret pitch length s).voices ≠ [] := by
  induction s with
  | rest | note => simp [interpret]
  | par a b ha hb => simp [interpret,ha]
  | seq a b ha hb =>
    intro e
    have eq := congrArg List.length e
    simp only [interpret,length_splice,List.length_nil] at eq
    exact ha (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((le_max_left ..).trans eq.le)))

theorem duration_interpret (pitch : P → SpelledPitch) (length : D → Duration) (s : ScoreTree P D) :
    (interpret pitch length s).duration = duration length s := by
  induction s with
  | rest | note => simp [interpret,duration,Musiclib.Core.Score.duration,Voice.elapsed,Event.duration]
  | par a b ha hb => exact (extent_append ..).trans (congrArg₂ max ha hb)
  | seq a b ha hb => exact (extent_splice _ _ _ ha.le (voices_nonempty _ _ b)).trans (congrArg (_+·) hb)

private def PositiveEvents (v : Voice) : Prop := ∀ e ∈ v.events, 0 < e.duration

private theorem positive_pad (t : Duration) (v : Voice) (hv : PositiveEvents v) : PositiveEvents (padTo t v) := by
  unfold padTo
  dsimp only
  split
  · exact hv
  next h =>
    intro e he
    obtain he | he := List.mem_append.mp he
    · exact hv e he
    · have eq := List.mem_singleton.mp he
      subst e
      exact lt_of_le_of_ne zero_le (Ne.symm h)

private theorem positive_splice (t : Duration) (vs ws : List Voice)
    (hl : ∀ v ∈ vs, PositiveEvents v) (hr : ∀ w ∈ ws, PositiveEvents w) :
    ∀ v ∈ splice t vs ws, PositiveEvents v := by
  induction ws generalizing vs with
  | nil => exact hl
  | cons w ws ih =>
    have joined (v : Voice) (hv : PositiveEvents v) : PositiveEvents ⟨(padTo t v).events ++ w.events⟩ := by
      intro e he
      exact (List.mem_append.mp he).elim (positive_pad t v hv e) (hr w (by simp) e)
    cases vs with
    | nil =>
      intro v hv
      obtain rfl | hv := List.mem_cons.mp hv
      · exact joined ⟨[]⟩ (by intro e; simp)
      · exact ih [] hl (fun z hz => hr z (by simp [hz])) v hv
    | cons u vs =>
      intro v hv
      obtain rfl | hv := List.mem_cons.mp hv
      · exact joined u (hl u (by simp))
      · exact ih vs (fun z hz => hl z (by simp [hz])) (fun z hz => hr z (by simp [hz])) v hv

/-- Strict positivity is required only at the leaves used by this tree. -/
def PositiveLeaves (length : D → Duration) : ScoreTree P D → Prop
  | .rest d | .note _ d => 0 < length d
  | .seq a b | .par a b => PositiveLeaves length a ∧ PositiveLeaves length b

/-- Positive leaf lengths yield positive output events even on ragged nested tracks. -/
theorem event_duration_pos (pitch : P → SpelledPitch) (length : D → Duration) (t : ScoreTree P D)
    (positive : PositiveLeaves length t) :
    ∀ v ∈ (interpret pitch length t).voices, ∀ e ∈ v.events, 0 < e.duration := by
  induction t with
  | rest d | note _ d => simpa [PositiveLeaves, interpret, Event.duration] using positive
  | seq a b ha hb => exact positive_splice _ _ _ (ha positive.1) (hb positive.2)
  | par a b ha hb => intro v hv; exact (List.mem_append.mp hv).elim (ha positive.1 v) (hb positive.2 v)

end Trackwise

namespace Score
variable {P : Type*}

@[match_pattern] abbrev rest (d : Duration) : Score P := ScoreTree.rest d
@[match_pattern] abbrev note (d : Duration) (p : P) : Score P := ScoreTree.note p d
@[match_pattern] abbrev seq (a b : Score P) : Score P := ScoreTree.seq a b
@[match_pattern] abbrev par (a b : Score P) : Score P := ScoreTree.par a b

/-- Elapsed time adds across a sequence and takes the longer branch in parallel. -/
abbrev duration (s : Score P) : Duration := Trackwise.duration id s

/-- Produce physical voices, joining tracks by position and padding up to each sequential entry. -/
abbrev interpret (pitch : P → SpelledPitch) (s : Score P) : Musiclib.Core.Score :=
  Trackwise.interpret pitch id s

/-- Every note and rest in this score has strictly positive duration. -/
abbrev Positive (s : Score P) : Prop := Trackwise.PositiveLeaves id s

theorem duration_interpret (pitch : P → SpelledPitch) (s : Score P) :
    (interpret pitch s).duration = duration s := Trackwise.duration_interpret pitch id s

theorem event_duration_pos (pitch : P → SpelledPitch) (s : Score P) (hs : Positive s) :
    ∀ v ∈ (interpret pitch s).voices, ∀ e ∈ v.events, 0 < e.duration :=
  Trackwise.event_duration_pos pitch id s hs

private def c : SpelledPitch := ⟨.C,0,4⟩
private def e : SpelledPitch := ⟨.E,0,4⟩
private def g : SpelledPitch := ⟨.G,0,4⟩

/-- Two successive notes produce two events on one track, including when either length is zero. -/
theorem single_track (d₁ d₂ : Duration) (p q : SpelledPitch) :
    (interpret id (.seq (.note d₁ p) (.note d₂ q))).voices =
      [⟨[.note p d₁, .note q d₂]⟩] := by
  simp [interpret, Trackwise.interpret, Trackwise.duration, splice, padTo, Voice.elapsed,
    Event.duration]

/-- The shorter left track needs one beat of silence. Both right notes enter at beat two. -/
theorem unequal_tracks :
    (interpret id (.seq (.par (.note 1 c) (.note 2 e)) (.par (.note 1 e) (.note 1 g)))).voices =
      [⟨[.note c 1, .rest 1, .note e 1]⟩, ⟨[.note e 2, .note g 1]⟩] := by decide +kernel

/-- Zero-length leaves survive, and the right-only second track starts after the full left span. -/
theorem zero_and_new_track :
    (interpret id (.seq (.seq (.rest 0) (.note 2 c)) (.par (.note 0 e) (.note 1 g)))).voices =
      [⟨[.rest 0, .note c 2, .note e 0]⟩, ⟨[.rest 2, .note g 1]⟩] := by decide +kernel

end Score
end Musiclib.Core.Algebraic
