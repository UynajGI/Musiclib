import Syntax.Polyphony.Thematic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation

namespace Musiclib.Syntax.Polyphony.Canon
open Musiclib.Core Musiclib.Syntax.Fugue

theorem scale_elapsed (r : Duration) (s : Subject) :
    elapsed (scaleTime r s) = r * elapsed s := by
  induction s with
  | nil => simp [scaleTime, elapsed, realize, Voice.elapsed]
  | cons x s ih =>
    change r * x.2 + elapsed (scaleTime r s) = r * (x.2 + elapsed s)
    rw [ih, mul_add]

theorem reverse_elapsed (s : Subject) : elapsed (retrograde s) = elapsed s := by
  simp [retrograde, elapsed, realize, Voice.elapsed, List.map_reverse]

theorem invert_elapsed (a : SpelledPitch) (s : Subject) : elapsed (invert a s) = elapsed s :=
  remap_elapsed _ _

theorem reverse_twice (s : Subject) : retrograde (retrograde s) = s := List.reverse_reverse s

def doubled (a b : SpelledPitch) : Interval :=
  ⟨2 * (b.diatonic - a.diatonic), 2 * (b.chromatic - a.chromatic)⟩

theorem invert_twice (a b : SpelledPitch) (s : Subject) :
    invert b (invert a s) = transpose (doubled a b) s := by
  simp only [invert, remapPitch, transpose, List.map_map]
  apply List.map_inj_left.mpr
  intro x _
  refine Prod.ext ?_ rfl
  apply SpelledPitch.ext_coordinates <;>
    simp only [Function.comp_apply, Interval.applyTo, doubled, SpelledPitch.diatonic_ofCoordinates,
      SpelledPitch.chromatic_ofCoordinates] <;> omega

theorem invert_same (a : SpelledPitch) (s : Subject) : invert a (invert a s) = s := by
  rw [invert_twice]
  simp [doubled, transpose, remapPitch, Interval.applyTo]

section Overlap
variable {I : Type} [Fintype I] [Nonempty I]

theorem common_interval (start stop : I → Duration) :
    (∃ a b, a < b ∧ ∀ i, start i ≤ a ∧ b ≤ stop i) ↔ ∀ i j, start i < stop j := by
  constructor
  · rintro ⟨a, b, ab, h⟩ i j
    exact (h i).1.trans_lt (ab.trans_le (h j).2)
  intro h
  obtain ⟨i, _, latest⟩ := Finset.exists_max_image Finset.univ start Finset.univ_nonempty
  obtain ⟨j, _, first⟩ := Finset.exists_min_image Finset.univ stop Finset.univ_nonempty
  exact ⟨_, _, h i j, fun k ↦ ⟨latest k (Finset.mem_univ _), first k (Finset.mem_univ _)⟩⟩

structure Part where
  entry : Entry
  shift : Interval
  ratio : Duration
  positive : 0 < ratio

def Part.music (p : Part) (s : Subject) := scaleTime p.ratio (transpose p.shift s)

def Part.stop (p : Part) (s : Subject) (score : Score) :=
  p.entry.onset score + Voice.elapsed
    (((p.entry.events score).drop p.entry.offset).take (p.music s).length)

theorem Part.stop_eq {p : Part} {s : Subject} {score : Score}
    (h : p.entry.matches score (p.music s)) :
    p.stop s score = p.entry.onset score + p.ratio * elapsed s := by
  rw [stop, h.2.2]
  change _ + elapsed (scaleTime p.ratio (transpose p.shift s)) = _
  rw [scale_elapsed, transpose, remap_elapsed]

theorem proportional_iff (p : I → Part) (s : Subject) (score : Score)
    (matchesAll : ∀ i, (p i).entry.matches score ((p i).music s)) :
    (∃ a b, a < b ∧ ∀ i, (p i).entry.onset score ≤ a ∧ b ≤ (p i).stop s score) ↔
      ∀ i j, (p i).entry.onset score < (p j).entry.onset score + (p j).ratio * elapsed s := by
  rw [common_interval (fun i ↦ (p i).entry.onset score) (fun i ↦ (p i).stop s score)]
  have finish (i : I) := Part.stop_eq (matchesAll i)
  simp only [finish]

end Overlap

structure Change where
  shift : Interval
  ratio : Duration
  lag : Duration

def Change.act (c : Change) (s : Subject) := scaleTime c.ratio (transpose c.shift s)

def Change.follow (c d : Change) : Change :=
  ⟨⟨c.shift.diatonic + d.shift.diatonic, c.shift.chromatic + d.shift.chromatic⟩,
    d.ratio * c.ratio, c.lag + d.lag⟩

theorem Change.act_follow (c d : Change) (s : Subject) :
    (c.follow d).act s = d.act (c.act s) := by
  simp [act, follow, transpose, remapPitch, scaleTime, Function.comp_def, Interval.applyTo_comp,
    mul_assoc]

def total : List Change → Change
  | [] => ⟨⟨0, 0⟩, 1, 0⟩
  | c :: cs => c.follow (total cs)

theorem cumulative (cs : List Change) (s : Subject) :
    cs.foldl (fun t c ↦ c.act t) s = (total cs).act s := by
  induction cs generalizing s with
  | nil => simp [total, Change.act, transpose, scaleTime, remapPitch, Interval.applyTo,
      Function.comp_def]
  | cons c cs ih => rw [List.foldl_cons, ih, total, Change.act_follow]

theorem total_lag (cs : List Change) : (total cs).lag = (cs.map Change.lag).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [total, Change.follow, ih]

def classes (s : Subject) := s.map fun x ↦ (x.1.pitchClass, x.2)

private theorem ratio_one {r d : Duration} (hd : 0 < d) (h : r * d = d) : r = 1 :=
  mul_right_cancel₀ hd.ne' (h.trans (one_mul d).symm)

theorem written_cycle (cs : List Change) (a : SpelledPitch) {d : Duration} (hd : 0 < d)
    (s : Subject) : cs.foldl (fun t c ↦ c.act t) ((a, d) :: s) = (a, d) :: s ↔
    (total cs).shift = ⟨0, 0⟩ ∧ (total cs).ratio = 1 := by
  rw [cumulative]
  constructor
  · intro h
    have first : ((total cs).shift.applyTo a, (total cs).ratio * d) = (a, d) :=
      (List.cons.inj h).1
    have hp := congrArg Prod.fst first
    have eq := Interval.between_applyTo (total cs).shift a
    change (total cs).shift.applyTo a = a at hp
    rw [hp] at eq
    exact ⟨eq.symm.trans (by simp [Interval.between]), ratio_one hd (congrArg Prod.snd first)⟩
  rintro ⟨hs, hr⟩
  simp [Change.act, hs, hr, transpose, remapPitch, scaleTime, Function.comp_def, Interval.applyTo]

theorem class_cycle (cs : List Change) (a : SpelledPitch) {d : Duration} (hd : 0 < d)
    (s : Subject) : classes (cs.foldl (fun t c ↦ c.act t) ((a, d) :: s)) = classes ((a, d) :: s) ↔
    (12 : ℤ) ∣ (total cs).shift.chromatic ∧ (total cs).ratio = 1 := by
  rw [cumulative]
  have same (p : SpelledPitch) : ((total cs).shift.applyTo p).pitchClass = p.pitchClass ↔
      (12 : ℤ) ∣ (total cs).shift.chromatic := by
    rw [eq_comm, Interval.same_class, Interval.between_applyTo]
  constructor
  · intro h
    have first : (((total cs).shift.applyTo a).pitchClass, (total cs).ratio * d) =
        (a.pitchClass, d) := (List.cons.inj h).1
    exact ⟨(same a).mp (congrArg Prod.fst first), ratio_one hd (congrArg Prod.snd first)⟩
  rintro ⟨hs, hr⟩
  have eq (p : SpelledPitch) := (same p).mpr hs
  simp only [classes, Change.act, hr, scaleTime, transpose, remapPitch, List.map_map,
    Function.comp_def, eq, one_mul]

theorem phase_cycle (cs : List Change) (start period : Duration) :
    (∃ k : ℕ, start + (total cs).lag = start + k * period) ↔
      ∃ k : ℕ, (cs.map Change.lag).sum = k * period := by
  simp only [total_lag, add_right_inj]

namespace Example

def parts : Fin 2 → Part :=
  ![⟨⟨0, 0⟩, ⟨0, 0⟩, 1, by decide⟩, ⟨⟨1, 1⟩, ⟨4, 7⟩, 2, by decide⟩]

def duet (delay : Duration) : Score := ⟨[realize theme, ⟨.rest delay ::
  (realize (augment (transpose ⟨4, 7⟩ theme))).events⟩]⟩

theorem meeting (delay : Duration) (h : delay = 2 ∨ delay = 3) :
    (∃ a b, a < b ∧ ∀ i, (parts i).entry.onset (duet delay) ≤ a ∧
      b ≤ (parts i).stop theme (duet delay)) ↔ delay = 2 := by
  have ok : ∀ i, (parts i).entry.matches (duet delay) ((parts i).music theme) := by
    rcases h with rfl | rfl <;> decide +kernel
  rw [proportional_iff parts theme _ ok]
  rcases h with rfl | rfl <;> decide +kernel

theorem octave_return :
    let c : Change := ⟨⟨7, 12⟩, 1, 3⟩
    classes (c.act theme) = classes theme ∧ c.act theme ≠ theme ∧ c.lag = elapsed theme := by
  decide +kernel

end Example
end Musiclib.Syntax.Polyphony.Canon
