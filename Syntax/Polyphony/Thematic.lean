import Mathlib.Tactic.Abel
import Syntax.Polyphony.Canon
import Syntax.Form.Sonata

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Syntax.Fugue

private def readFrom (p : SpelledPitch) (xs : List (Interval × Duration)) : Subject :=
  xs.map fun x ↦ (x.1.applyTo p, x.2)

private theorem recover (p : SpelledPitch) (d : Duration) (s : Subject) :
    readFrom p (shape ((p, d) :: s)) = (p, d) :: s := by
  simp [readFrom, shape, Function.comp_def]

theorem transpose_iff (p q : SpelledPitch) (d e : Duration) (s t : Subject) (i : Interval) :
    transpose i ((p, d) :: s) = (q, e) :: t ↔
      shape ((p, d) :: s) = shape ((q, e) :: t) ∧ i = Interval.between p q := by
  constructor
  · intro h
    have first : i.applyTo p = q := congrArg Prod.fst (List.cons.inj h).1
    exact ⟨(transpose_shape i _).symm.trans (congrArg shape h),
      by rw [← first, Interval.between_applyTo]⟩
  · rintro ⟨h, rfl⟩
    have eq := congrArg (readFrom q) ((transpose_shape (Interval.between p q) _).trans h)
    rw [recover] at eq
    simpa only [transpose, remapPitch, List.map_cons, Interval.applyTo_between, recover] using eq

theorem unique_transpose {s : Subject} (hs : s ≠ []) (t : Subject) :
    (∃! i, transpose i s = t) ↔ shape s = shape t := by
  obtain _ | ⟨⟨p, d⟩, s⟩ := s
  · exact (hs rfl).elim
  cases t with
  | nil => simp [ExistsUnique, transpose, remapPitch, shape]
  | cons x t =>
    obtain ⟨q, e⟩ := x
    simp only [transpose_iff]
    exact ⟨fun h ↦ h.choose_spec.1.1, fun h ↦ ⟨_, ⟨h, rfl⟩, fun _ hi ↦ hi.2⟩⟩

theorem tonal_shape (tonic : PitchClass12) (s : Subject) :
    shape (answer tonic .tonal s) = shape s ↔
      (∀ x ∈ s, x.1.pitchClass = tonic + 7) ∨ (∀ x ∈ s, x.1.pitchClass ≠ tonic + 7) := by
  constructor
  · intro h
    by_cases empty : s = []
    · simp [empty]
    obtain ⟨i, eq, _⟩ := (unique_transpose empty _).mpr h.symm
    have displacement (x : SpelledPitch × Duration) (hx : x ∈ s) :
        Interval.between x.1 (response tonic .tonal x.1) = i := by
      have e : i.applyTo x.1 = response tonic .tonal x.1 :=
        congrArg Prod.fst (List.map_inj_left.mp eq x hx)
      rw [← e, Interval.between_applyTo]
    by_cases all : ∀ x ∈ s, x.1.pitchClass = tonic + 7
    · exact Or.inl all
    push Not at all
    obtain ⟨x, hx, hn⟩ := all
    have hi := displacement x hx
    simp [response, hn] at hi
    right
    intro y hy he
    have hj := displacement y hy
    rw [dominant_adjusted he, ← hi] at hj
    exact absurd hj (by decide)
  · rintro (all | none)
    · suffices eq : answer tonic .tonal s = transpose ⟨3, 5⟩ s by rw [eq, transpose_shape]
      apply List.map_inj_left.mpr
      intro x hx
      simp [response, all x hx]
    · suffices eq : answer tonic .tonal s = transpose ⟨4, 7⟩ s by rw [eq, transpose_shape]
      apply List.map_inj_left.mpr
      intro x hx
      simp [response, none x hx]

theorem real_shape (tonic : PitchClass12) (s : Subject) :
    shape (answer tonic .real s) = shape s := by
  have eq : response tonic .real = (⟨4, 7⟩ : Interval).applyTo := by
    funext p
    simp [response]
  rw [answer, eq]
  exact transpose_shape ⟨4, 7⟩ s

theorem Canon.common_iff {c : Canon} {s : Score} (valid : c.Valid s) :
    (∃ a b : Duration, a < b ∧ c.leader.onset s ≤ a ∧ b ≤ c.leader.onset s + elapsed c.subject ∧
      ∀ f ∈ c.followers, f.entry.onset s ≤ a ∧
        b ≤ f.entry.onset s + elapsed (transpose f.interval c.subject)) ↔
    c.followers.length * c.delay < elapsed c.subject := by
  have entry (i : ℕ) (hi : i < c.followers.length) :
      c.followers[i].entry.onset s = c.leader.onset s + (i + 1 : Duration) * c.delay := by
    apply (valid.2.2.2.2.2.2 (c.followers[i], i) _).2
    exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
  constructor
  · rintro ⟨a, b, hab, _, hb, h⟩
    have hn := valid.2.2.2.2.1
    let i := c.followers.length - 1
    have hi : i < c.followers.length := by unfold i; omega
    have ha := (h _ (List.getElem_mem hi)).1
    rw [entry i hi, ← Nat.cast_succ, show i.succ = c.followers.length by unfold i; omega] at ha
    exact lt_of_add_lt_add_left (ha.trans_lt (hab.trans_le hb))
  · intro h
    refine ⟨_, _, add_lt_add_right h (c.leader.onset s),
      le_add_of_nonneg_right (zero_le _), le_rfl, ?_⟩
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    rw [entry i hi, transpose, remap_elapsed, ← Nat.cast_succ]
    have bound : (i.succ : Duration) ≤ c.followers.length := by
      exact_mod_cast Nat.succ_le_of_lt hi
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right bound (zero_le _)) _,
      add_le_add_left (le_add_of_nonneg_right (zero_le _)) _⟩

end Musiclib.Syntax.Polyphony

namespace Musiclib.Syntax.Sonata
open Musiclib.Core Musiclib.Syntax.Polyphony Musiclib.Syntax.Fugue

theorem secondary_transposition (k l : Key) (p q : SpelledPitch) (d e : Duration)
    (s t : Subject) :
    (∃! i : Interval, transpose i ((p, d) :: s) = (q, e) :: t ∧
      l = k + (i.chromatic : PitchClass12)) ↔
      shape ((p, d) :: s) = shape ((q, e) :: t) ∧ q.pitchClass - l = p.pitchClass - k := by
  have pc : q.pitchClass = p.pitchClass + ((Interval.between p q).chromatic : PitchClass12) :=
    by simpa using Interval.pitchClass_applyTo (Interval.between p q) p
  simp only [transpose_iff]
  constructor
  · rintro ⟨_, ⟨⟨h, rfl⟩, rfl⟩, _⟩
    exact ⟨h, by rw [pc]; abel⟩
  · rintro ⟨h, eq⟩
    refine ⟨_, ⟨⟨h, rfl⟩, ?_⟩, fun _ hi ↦ hi.1.2⟩
    rw [pc] at eq
    calc
      l = p.pitchClass + ((Interval.between p q).chromatic : PitchClass12) -
          (p.pitchClass + ((Interval.between p q).chromatic : PitchClass12) - l) := by abel
      _ = _ := by rw [eq]; abel

end Musiclib.Syntax.Sonata
