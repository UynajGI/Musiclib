import Syntax.Styles.Flow
import Syntax.Styles.Arrangements

namespace Musiclib.Syntax.Styles.Rock.Polymeter
open Musiclib.Meter Electronic Flow

structure Pattern where
  strokes : List Stroke
  kit : Drums
  snare : Electronic.Step
  lyrics : List Syllable
  marked : Syllable
  vocalLength : ℕ
  guitarPos : 0 < (groups strokes).sum
  vocalPos : 0 < vocalLength

abbrev Played (g : Guitar) (copies : ℕ) (trace : List Stroke) (p : Pattern) :=
  Riff g copies p.strokes trace ∧ Backbeat p.kit ∧ p.snare ∈ p.kit.snare ∧
  p.marked ∈ stresses p.lyrics ∧ ∀ x ∈ p.lyrics, 0 ≤ x.onset ∧ x.onset < p.vocalLength

def layers (p : Pattern) : List Grid :=
  [⟨2*(groups p.strokes).sum,0,Nat.mul_pos (by decide) p.guitarPos⟩,
   ⟨16,p.snare.val,by decide⟩,⟨p.vocalLength,p.marked.onset,p.vocalPos⟩]

theorem period (p : Pattern) : cycleLength (layers p) =
    Nat.lcm (2*(groups p.strokes).sum) (Nat.lcm 16 p.vocalLength) := by
  simp [layers, cycleLength]

theorem returns {g : Guitar} {copies : ℕ} {trace : List Stroke} {p : Pattern}
    (h : Played g copies trace p) {t : ℤ} (hit : Joint (layers p) t) :
    Joint (layers p) (t + ((2*(groups trace).sum : ℕ) : ℤ)) ↔
      16 ∣ 2*(groups trace).sum ∧ p.vocalLength ∣ 2*(groups trace).sum := by
  rw [joint_solutions hit, add_sub_cancel_left, period]
  have first : 2*(groups p.strokes).sum ∣ 2*(groups trace).sum := by
    rw [riff_duration h.1]
    exact ⟨copies, by ring⟩
  have lc (a b c : ℕ) : Nat.lcm a b ∣ c ↔ a ∣ c ∧ b ∣ c :=
    ⟨fun d ↦ ⟨(Nat.dvd_lcm_left _ _).trans d,(Nat.dvd_lcm_right _ _).trans d⟩,
      fun d ↦ Nat.lcm_dvd d.1 d.2⟩
  rw [Int.natCast_dvd_natCast, lc, lc, and_iff_right first]

theorem bar_iff {xs : List Grid} {t : ℤ} (hit : Joint xs t) (m : Grid) :
    (∃ u, Joint (m :: xs) u) ↔ (Nat.gcd m.period (cycleLength xs) : ℤ) ∣ t-m.phase := by
  let g : Grid := ⟨cycleLength xs,t,cycle_pos xs⟩
  have test (u : ℤ) : Joint (m :: xs) u ↔ m.Hit u ∧ g.Hit u := by
    rw [Joint, List.forall_mem_cons]
    exact and_congr Iff.rfl (joint_solutions hit u)
  simp only [test]
  rw [coincidence, compatible, decide_eq_true_eq]

theorem hit_scale (k : ℕ) (hk : 0 < k) (g : Grid) (t : ℤ) :
    (enlarge k hk g).Hit (k*t) ↔ g.Hit t := by
  have h : 0 < (k : ℤ) := by exact_mod_cast hk
  rw [← phase_zero, ← phase_zero, phase_scale, mul_eq_zero, or_iff_right h.ne']

theorem joint_scale (k : ℕ) (hk : 0 < k) (xs : List Grid) (t : ℤ) :
    Joint (xs.map (enlarge k hk)) (k*t) ↔ Joint xs t := by
  simp only [Joint, List.forall_mem_map, hit_scale]

theorem all_scaled (k : ℕ) (hk : 0 < k) (g : Grid) (gs : List Grid) (t : ℤ) :
    Joint ((g :: gs).map (enlarge k hk)) t ↔ ∃ u : ℤ, t = k*u ∧ Joint (g :: gs) u := by
  constructor
  · intro h
    have first := h (enlarge k hk g) (by simp)
    obtain ⟨x,hx⟩ := first
    simp only [enlarge, Nat.cast_mul] at hx
    have eq : t = k*(g.phase+g.period*x) := by rw [mul_add, ← mul_assoc, ← hx]; ring
    exact ⟨_,eq,(joint_scale k hk (g :: gs) _).mp (eq ▸ h)⟩
  rintro ⟨u,rfl,h⟩
  exact (joint_scale k hk _ _).mpr h

theorem period_scale (k : ℕ) (hk : 0 < k) (g : Grid) (gs : List Grid) :
    cycleLength ((g :: gs).map (enlarge k hk)) = k * cycleLength (g :: gs) := by
  induction gs generalizing g with
  | nil => simp [enlarge, cycleLength]
  | cons a gs ih =>
    rw [List.map_cons, cycleLength, ih, cycleLength]
    exact Nat.lcm_mul_left _ _ _

namespace Example
private def unit : List Stroke :=
  [⟨⟨⟨0,0⟩,⟨1,2⟩,none⟩,3⟩,⟨⟨⟨0,3⟩,⟨1,5⟩,none⟩,3⟩]
private def word : Syllable := ⟨"潮",6,0,some 0,true⟩
private def pattern : Pattern :=
  ⟨unit,⟨[0,8],[4,12],[0,2,4,6,8,10,12,14]⟩,4,[word],word,10,by decide,by decide⟩

theorem ensemble : Played standard 2 (unit ++ unit) pattern ∧
    ¬ Played dropD 2 (unit ++ unit) pattern ∧
    ¬ Played standard 2 (unit ++ unit) { pattern with snare := 0 } ∧
    ¬ Played standard 2 (unit ++ unit) { pattern with marked := {word with accent := false} } := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem alignment :
    (∀ t, Joint (layers pattern) t ↔ (240 : ℤ) ∣ t-36) ∧
    (∃ t, Joint (⟨12,0,by decide⟩ :: layers pattern) t) ∧
    ¬∃ t, Joint (⟨16,0,by decide⟩ :: layers pattern) t := by
  have hit : Joint (layers pattern) 36 := by decide +kernel
  refine ⟨?_, (bar_iff hit _).mpr (by decide), fun h ↦ ?_⟩
  · intro t
    rw [joint_solutions hit, show cycleLength (layers pattern) = 240 by decide]
    norm_num
  exact (by decide : ¬(Nat.gcd 16 (cycleLength (layers pattern)) : ℤ) ∣ (36-0 : ℤ))
    ((bar_iff hit _).mp h)

end Example
end Musiclib.Syntax.Styles.Rock.Polymeter
