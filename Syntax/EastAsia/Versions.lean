import Syntax.EastAsia.Editions
import Syntax.EastAsia.Shamisen

namespace Musiclib.Syntax.EastAsia
open Musiclib.Core

namespace Gagaku

theorem repeat_transfer {ι : Type} (order : List ι) (score : ι → List Passage) (m n : Choshi) :
    (order.flatMap score).map (transfer m n) =
      order.flatMap (fun i ↦ (score i).map (transfer m n)) := by
  induction order with
  | nil => rfl
  | cons i is ih => simp only [List.flatMap_cons, List.map_append, ih]

theorem per_visit {ι : Type} (order : List ι) (score : ι → List PitchClass12)
    (a b : ι → PitchClass12) :
    order.map (fun i ↦ (score i).map (fun x ↦ x + a i)) =
      order.map (fun i ↦ (score i).map (fun x ↦ x + b i)) ↔
      ∀ i ∈ order, score i ≠ [] → a i = b i := by
  induction order with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.cons.injEq, ih, List.forall_mem_cons]
    refine and_congr ?_ Iff.rfl
    cases score i with
    | nil => simp
    | cons x xs =>
      constructor
      · intro h _; exact add_left_cancel (List.cons.inj h).1
      · intro h; rw [h (by simp)]

theorem silent_visit : ([] : List PitchClass12).map (· + 1) = [].map (· + 2) ∧
    ([0] : List PitchClass12).map (· + 1) ≠ [0].map (· + 2) := by decide +kernel

end Gagaku

namespace Shakuhachi

def track {ι : Type} (p : SpelledPitch) (h : ι → OpenHoles) (o : ι → Bool) (d : ι → ℤ) :=
  fun i ↦ center p ⟨h i,o i,.neutral⟩ + d i

theorem different {ι : Type} (p q : SpelledPitch) (h : ι → OpenHoles) (o u : ι → Bool)
    (d e : ι → ℤ) : track p h o d ≠ track q h u e ↔
      ∃ i, 100 * (p.chromatic + if o i then 12 else 0) + d i ≠
        100 * (q.chromatic + if u i then 12 else 0) + e i := by
  rw [Ne, funext_iff, not_forall]
  apply exists_congr
  intro i
  simp only [track, center]
  omega

theorem compensation (p : SpelledPitch) (h : OpenHoles) :
    center p ⟨h,true,.neutral⟩ - 1200 = center p ⟨h,false,.neutral⟩ := by
  simp [center]; omega

end Shakuhachi

namespace Shamisen

def stoppedCents (t : Tuning) (c : Course) (stop bend : ℤ) :=
  100 * (openPitch t c + stop) + bend

theorem retuned (p stop x y : ℤ) :
    stoppedCents (hon p) .ni stop x = stoppedCents (niAgari p) .ni stop y ↔ x = y + 200 := by
  simp only [stoppedCents, hon, niAgari, openPitch]; omega

theorem nucleus_iff (p q : ℤ) (xs : List ℤ) :
    (inMiyako p xs = true ∧ inMiyako q xs = false) ↔
      (∀ x ∈ xs, (x - p) % 12 ∈ miyakobushi 0) ∧
      ∃ x ∈ xs, (x - q) % 12 ∉ miyakobushi 0 := by
  simp only [inMiyako, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hne, hp⟩, hq⟩
    have bad : ¬ ∀ x ∈ xs, (x - q) % 12 ∈ miyakobushi 0 := fun h ↦ hq ⟨hne,h⟩
    exact ⟨hp, by simpa only [not_forall, exists_prop] using bad⟩
  · rintro ⟨hp, x, hx, bad⟩
    exact ⟨⟨List.ne_nil_of_mem hx, hp⟩, fun h ↦ bad (h.2 x hx)⟩

theorem nucleus : inMiyako 0 [0,1,5] = true ∧ inMiyako 7 [0,1,5] = false ∧
    inMiyako 0 [0] = true ∧ inMiyako 7 [0] = true := by decide +kernel

end Shamisen

namespace Gugak

def attacks (t : ℚ) : List ℚ → List ℚ
  | [] => []
  | d :: ds => t :: attacks (t + d) ds

theorem merge_grid (t a b : ℚ) (ds : List ℚ) :
    attacks t (a :: b :: ds) = t :: (t+a) :: attacks (t+(a+b)) ds ∧
    attacks t ((a+b) :: ds) = t :: attacks (t+(a+b)) ds := by
  simp [attacks, add_assoc]

theorem internal_attack (t a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    t < t+a ∧ t+a < t+(a+b) ∧ t+a ∉ attacks t [a+b] := by
  simp only [attacks, List.mem_singleton]
  exact ⟨by linarith, by linarith, by linarith⟩

def readPair (t d : ℚ) (x y : Char) := [(x,t),(y,t+d)]

theorem order_iff (t d : ℚ) (x y : Char) :
    List.Perm [x,y] [y,x] ∧ (readPair t d x y = readPair t d y x ↔ x = y) := by
  refine ⟨List.Perm.swap _ _ _, ?_⟩
  constructor
  · intro h
    exact congrArg Prod.fst (List.cons.inj h).1
  · rintro rfl; rfl

theorem layout_erased : List.Perm ['黃','太'] ['太','黃'] ∧
    [('黃',(0 : ℚ)),('太',1/2)] ≠ [('太',0),('黃',1/2)] := by
  exact ⟨List.Perm.swap _ _ _, by decide⟩

end Gugak

namespace Sanjo

structure Realization where
  modeShift : ℤ
  cycles : ℕ
  line : List (ℤ × ℚ)

def render (r : Realization) :=
  (List.replicate r.cycles (r.line.map fun x ↦ (x.1 + r.modeShift,x.2))).flatten

def playback (r : Part → Realization) (xs : List Part) :=
  (xs.flatMap expand).flatMap fun p ↦ render (r p)

theorem performance_iff (r s : Part → Realization) (xs ys : List Part)
    (hx : recognized xs = true) (hy : recognized ys = true) :
    playback r xs = playback s ys ↔ ∀ i : ℕ,
      (eight.flatMap fun p ↦ render (r p))[i]? = (eight.flatMap fun p ↦ render (s p))[i]? := by
  unfold playback
  rw [same_outline xs hx, same_outline ys hy]
  exact ⟨fun h i ↦ by rw [h], fun h ↦ List.ext_getElem? h⟩

theorem lost_boundary (r : Part → Realization) : playback r seven = playback r eight ∧
    seven[3]? = eight[3]? ∧ seven[4]? ≠ eight[4]? ∧ seven[5]? = eight[6]? := by
  exact ⟨rfl, by decide⟩

abbrev Tone := PitchClass12 × Duration

structure Setting (j : Jangdan) where
  source : Performance
  pattern : source.pattern = j
  checked : source.check = true
  target : Gugak.Mode
  tonic : PitchClass12
  repeats : ℕ

namespace Setting
variable {j : Jangdan} (s : Setting j)

theorem constraints :
    fits j s.source.beats = true ∧ (∀ x ∈ s.source.notes, 0 < x.2) ∧
    (s.source.notes.map Prod.snd).sum = s.source.beats.flatten.sum ∧
    (Gugak.analyze s.source.mode s.source.gung (s.source.notes.map Prod.fst)).isSome = true ∧
    (s.source.notes.map Prod.fst).getLast? = some s.source.gung := by
  have h := s.checked
  simp only [Performance.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, s.pattern] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2.symm, h.1.2, h.2⟩

def degrees := (Gugak.analyze s.source.mode s.source.gung
  (s.source.notes.map Prod.fst)).get s.constraints.2.2.2.1

theorem decoded : Gugak.analyze s.source.mode s.source.gung (s.source.notes.map Prod.fst) =
    some s.degrees := (Option.some_get _).symm

private theorem pitches (m : Gugak.Mode) (g : PitchClass12) (xs : List PitchClass12)
    (ds : List (Fin 5)) (h : Gugak.analyze m g xs = some ds) :
    ds.map (Gugak.pitch m g) = xs := by
  induction xs generalizing ds with
  | nil => simp [Gugak.analyze] at h; subst ds; rfl
  | cons x xs ih =>
    cases hx : Gugak.degree m g x with
    | none => simp [Gugak.analyze, hx] at h
    | some i =>
      cases ht : Gugak.analyze m g xs with
      | none => simp [Gugak.analyze, hx, ht] at h
      | some is =>
        simp [Gugak.analyze, hx, ht] at h
        subst ds
        unfold Gugak.degree at hx
        have e := List.find?_some hx
        simp only [decide_eq_true_eq] at e
        simp [Gugak.pitch, e, add_comm g, show is.map (Gugak.pitch m g) = xs from ih is ht]

theorem converted :
    Gugak.recast s.source.mode s.target s.source.gung s.tonic (s.source.notes.map Prod.fst) =
      some (s.degrees.map (Gugak.pitch s.target s.tonic)) ∧
    Gugak.recast s.target s.source.mode s.tonic s.source.gung
      (s.degrees.map (Gugak.pitch s.target s.tonic)) = some (s.source.notes.map Prod.fst) := by
  simp only [Gugak.recast, s.decoded, Gugak.analyze_pitches, Option.map_some,
    pitches _ _ _ _ s.decoded, and_self]

def cycle : List Tone :=
  (s.degrees.map (Gugak.pitch s.target s.tonic)).zip (s.source.notes.map Prod.snd)

theorem cycle_data : s.cycle.map Prod.fst = s.degrees.map (Gugak.pitch s.target s.tonic) ∧
    s.cycle.map Prod.snd = s.source.notes.map Prod.snd := by
  have len := congrArg List.length (pitches _ _ _ _ s.decoded)
  simp only [List.length_map] at len
  have paired (as : List PitchClass12) (bs : List Duration) (h : as.length = bs.length) :
      (as.zip bs).map Prod.fst = as ∧ (as.zip bs).map Prod.snd = bs := by
    induction as generalizing bs with
    | nil => cases bs <;> simp_all
    | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        obtain ⟨h₁,h₂⟩ := ih bs (Nat.succ.inj h)
        simp [h₁,h₂]
  exact paired _ _ (by simp only [List.length_map, len])

def play := (List.replicate (s.repeats + 1) s.cycle).flatten

theorem play_ne_nil : s.play ≠ [] := by
  intro h
  have hc : s.cycle = [] := by
    rw [play, List.replicate_succ, List.flatten_cons] at h
    exact (List.append_eq_nil_iff.mp h).1
  have hs := s.cycle_data.2
  rw [hc, List.map_nil] at hs
  have hn : s.source.notes = [] := List.map_eq_nil_iff.mp hs.symm
  have he := s.constraints.2.2.2.2
  simp [hn] at he

theorem timing : (s.play.map Prod.snd).sum = (s.repeats + 1) • s.source.beats.flatten.sum ∧
    ∀ i, phase j (i + s.source.beats.flatten.length) = phase j i := by
  refine ⟨?_, same_phase j _ s.constraints.1⟩
  unfold play
  generalize s.repeats + 1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih,
      s.cycle_data.2, s.constraints.2.2.1, succ_nsmul, add_comm]

end Setting

structure Program where
  measured : (j : Jangdan) → Setting j
  prelude : List Tone
  finale : List Tone

namespace Program

def sectionNotes (p : Program) : Part → List Tone
  | .measured j => (p.measured j).play
  | .daseureum => p.prelude
  | .hwimori => p.finale
  | .lateJajin => (p.measured .gutgeori).play ++ (p.measured .jajinGutgeori).play

def trace (p : Program) (xs : List Part) : List (ℕ × Tone) :=
  (origins xs).flatMap fun q ↦ (p.sectionNotes q.2).map (q.1, ·)

theorem erase (p : Program) (xs : List Part) :
    (p.trace xs).map Prod.snd = (xs.flatMap expand).flatMap p.sectionNotes := by
  rw [← origins_expand, List.flatMap_map]
  simp [trace, List.map_flatMap, Function.comp_def]

def atNote (p : Program) : List Part → ℕ → Option Tone
  | [], _ => none
  | x :: xs, i =>
    if i < (p.sectionNotes x).length then (p.sectionNotes x)[i]?
    else p.atNote xs (i - (p.sectionNotes x).length)

theorem atNote_eq (p : Program) (xs : List Part) (i : ℕ) :
    p.atNote xs i = (xs.flatMap p.sectionNotes)[i]? := by
  induction xs generalizing i with
  | nil => simp [atNote]
  | cons x xs ih =>
    rw [atNote, List.flatMap_cons]
    split
    · next h => exact (List.getElem?_append_left h).symm
    · next h => rw [List.getElem?_append_right (le_of_not_gt h), ih]

theorem equal_sound_iff (p q : Program) {xs ys : List Part}
    (hx : recognized xs = true) (hy : recognized ys = true) :
    (p.trace xs).map Prod.snd = (q.trace ys).map Prod.snd ↔
      ∀ i, p.atNote eight i = q.atNote eight i := by
  rw [erase, erase, same_outline xs hx, same_outline ys hy]
  simp only [atNote_eq]
  exact ⟨fun h i ↦ by rw [h], fun h ↦ List.ext_getElem? h⟩

theorem split_trace (p : Program) :
    (p.trace seven).map Prod.snd = (p.trace eight).map Prod.snd ∧
    p.trace seven ≠ p.trace eight := by
  refine ⟨(equal_sound_iff p p (xs := seven) (ys := eight) (by decide) (by decide)).mpr
    (fun _ ↦ rfl), ?_⟩
  let tag := fun (q : ℕ × Part) ↦ (p.sectionNotes q.2).map (q.1, ·)
  let common := [(0,Part.daseureum),(1,.measured .jinyang),(2,.measured .jungmori),
    (3,.measured .jungjungmori),(4,.measured .gutgeori)]
  let suffix := fun n : ℕ ↦ [(n,Part.measured .jajinGutgeori),
    (n+1,.measured .jajinmori),(n+2,.hwimori)]
  change (common ++ suffix 4).flatMap tag ≠ (common ++ suffix 5).flatMap tag
  rw [List.flatMap_append, List.flatMap_append]
  intro h
  have hd := congrArg List.head? (List.append_cancel_left h)
  have ne := (p.measured .jajinGutgeori).play_ne_nil
  cases eq : (p.measured .jajinGutgeori).play with
  | nil => exact ne eq
  | cons x xs => simp [suffix, tag, sectionNotes, eq] at hd

end Program

end Sanjo
end Musiclib.Syntax.EastAsia
