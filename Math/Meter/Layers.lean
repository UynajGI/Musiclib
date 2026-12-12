import Math.Meter.Grid
import Mathlib.Tactic.LinearCombination
import Math.Global.Indian
import Math.Transformational.TotalSerialism

namespace Musiclib.Meter
open Musiclib.Core

structure Grid where
  period : ℕ
  phase : ℤ
  positive : 0 < period

abbrev Grid.Hit (g : Grid) (t : ℤ) := (g.period : ℤ) ∣ t - g.phase

def compatible (g h : Grid) : Bool :=
  decide ((Nat.gcd g.period h.period : ℤ) ∣ h.phase - g.phase)

theorem coincidence (g h : Grid) :
    (∃ t, g.Hit t ∧ h.Hit t) ↔ compatible g h = true := by
  rw [compatible, decide_eq_true_eq]
  constructor
  · rintro ⟨t,hg,hh⟩
    have l : (Nat.gcd g.period h.period : ℤ) ∣ g.period := by
      exact_mod_cast Nat.gcd_dvd_left g.period h.period
    have r : (Nat.gcd g.period h.period : ℤ) ∣ h.period := by
      exact_mod_cast Nat.gcd_dvd_right g.period h.period
    convert dvd_sub (l.trans hg) (r.trans hh) using 1
    ring
  · rintro ⟨k,hk⟩
    rw [Nat.gcd_eq_gcd_ab] at hk
    let x := Nat.gcdA g.period h.period * k
    refine ⟨g.phase + g.period * x, ⟨x, by ring⟩, -Nat.gcdB g.period h.period * k, ?_⟩
    unfold x
    linear_combination -hk

theorem Grid.advance (g : Grid) {t : ℤ} (h : g.Hit t) (n : ℕ) :
    g.Hit (t + n) ↔ g.period ∣ n := by
  unfold Hit at h ⊢
  constructor
  · intro k
    have diff := dvd_sub k h
    rw [show t + (n : ℤ) - g.phase - (t - g.phase) = (n : ℤ) by ring] at diff
    exact_mod_cast diff
  · intro k
    have d : (g.period : ℤ) ∣ (n : ℤ) := by exact_mod_cast k
    rw [show t + (n : ℤ) - g.phase = t - g.phase + n by ring]
    exact dvd_add h d

theorem joint_advance {g h : Grid} {t : ℤ} (a : g.Hit t) (b : h.Hit t) (n : ℕ) :
    g.Hit (t + n) ∧ h.Hit (t + n) ↔ Nat.lcm g.period h.period ∣ n := by
  rw [g.advance a, h.advance b]
  exact ⟨fun p ↦ Nat.lcm_dvd p.1 p.2,
    fun d ↦ ⟨(Nat.dvd_lcm_left _ _).trans d,(Nat.dvd_lcm_right _ _).trans d⟩⟩

theorem first_joint {g h : Grid} {n : ℕ} (a : g.Hit n) (b : h.Hit n)
    (small : n < Nat.lcm g.period h.period) :
    IsLeast {m : ℕ | g.Hit m ∧ h.Hit m} n := by
  refine ⟨⟨a,b⟩,?_⟩
  intro m hm
  change g.Hit m ∧ h.Hit m at hm
  by_contra! lt
  have eq : (m : ℤ) + ((n - m : ℕ) : ℤ) = n := by omega
  have d := (joint_advance hm.1 hm.2 (n - m)).mp (by rw [eq]; exact ⟨a,b⟩)
  have bound := Nat.le_of_dvd (by omega : 0 < n - m) d
  omega

def waltz : Grid := ⟨84,0,by decide⟩
def giantSteps : Grid := ⟨64,8,by decide⟩

theorem chorus_alignment :
    IsLeast {m : ℕ | waltz.Hit m ∧ giantSteps.Hit m} 840 ∧
    (∀ n : ℕ, waltz.Hit (840 + n) ∧ giantSteps.Hit (840 + n) ↔ 1344 ∣ n) ∧
    compatible waltz {giantSteps with phase := 9} = false ∧ Nat.lcm 3 4 = 12 := by
  have a : waltz.Hit 840 := by decide +kernel
  have b : giantSteps.Hit 840 := by decide +kernel
  refine ⟨first_joint a b (by decide +kernel), ?_, by decide +kernel, by decide +kernel⟩
  intro n
  exact joint_advance a b n

def Grid.subdivision (g : Grid) (finer : Grid) : Bool :=
  decide (finer.period ∣ g.period ∧ finer.Hit g.phase)

theorem finer_hit {g f : Grid} (h : g.subdivision f = true) {t : ℤ} (ht : g.Hit t) :
    f.Hit t := by
  simp only [Grid.subdivision, decide_eq_true_eq] at h
  have hd : (f.period : ℤ) ∣ g.period := by exact_mod_cast h.1
  unfold Grid.Hit
  convert dvd_add (hd.trans ht) h.2 using 1
  ring

structure Track where
  meter : Plan
  beats : List Grid

def Track.fits (x : Track) (v : Voice) (tick : Duration) : Bool :=
  decide (x.meter.Fits ⟨[v]⟩) && !x.beats.isEmpty &&
  (x.beats.zip x.beats.tail).all (fun ab ↦ ab.1.subdivision ab.2) &&
  x.beats.head?.any (fun g ↦ x.meter.bars.zipIdx.all fun bi ↦
    decide (bi.1.length = g.period * tick ∧
      ∃ n ∈ List.range (g.period * (bi.2 + 1) + 1),
        x.meter.start bi.2 = n * tick ∧ g.Hit n))

def polymeter (s : Score) (tracks : List Track) (tick : Duration) : Bool :=
  decide (0 < tick ∧ 2 ≤ tracks.length ∧ tracks.length = s.voices.length) &&
  (tracks.zip s.voices).all (fun tv ↦ tv.1.fits tv.2 tick && tv.1.meter.duration == s.duration)

structure Segment where
  beats : ℚ
  secondsPerBeat : ℚ
  long : 0 < beats
  rising : 0 < secondsPerBeat

def warp : List Segment → ℚ → ℚ
  | [], t => t
  | s :: ss, t => if t ≤ s.beats then t * s.secondsPerBeat
    else s.beats * s.secondsPerBeat + warp ss (t - s.beats)

theorem warp_zero (xs : List Segment) : warp xs 0 = 0 := by
  cases xs with
  | nil => rfl
  | cons s ss => simp [warp,s.long.le]

theorem increasing (xs : List Segment) : StrictMono (warp xs) := by
  induction xs with
  | nil => exact fun _ _ h ↦ h
  | cons s ss ih =>
    intro a b hab
    rw [warp,warp]
    split_ifs with ha hb hb
    · exact mul_lt_mul_of_pos_right hab s.rising
    · have ht := ih (show 0 < b - s.beats by linarith)
      rw [warp_zero] at ht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha s.rising.le)
        (lt_add_of_pos_right _ ht)
    · linarith
    · exact add_lt_add_right (ih (sub_lt_sub_right hab _)) _

theorem total_time (xs : List Segment) :
    warp xs (xs.map Segment.beats).sum = (xs.map fun s ↦ s.beats * s.secondsPerBeat).sum := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    have hn : 0 ≤ (ss.map Segment.beats).sum :=
      List.sum_nonneg fun _ hm ↦ by
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
        exact x.long.le
    simp only [List.map_cons,List.sum_cons,warp]
    split
    · have hz : (ss.map Segment.beats).sum = 0 := by linarith
      rw [hz,warp_zero] at ih
      rw [hz,← ih]
      ring
    · rw [add_sub_cancel_left,ih]

theorem layers_example :
    let g : Grid := ⟨4,0,by decide⟩
    let h : Grid := ⟨6,2,by decide⟩
    let v : Voice := ⟨[.note ⟨.C,0,4⟩ 12]⟩
    let a : Track := ⟨⟨List.replicate 3 (full common)⟩,[g,⟨2,0,by decide⟩]⟩
    let b : Track := ⟨⟨List.replicate 4 (full triple)⟩,[⟨3,0,by decide⟩]⟩
    compatible g h = true ∧ compatible g {h with phase := 1} = false ∧
    polymeter ⟨[v,v]⟩ [a,b] 1 = true ∧ polymeter ⟨[v,v]⟩ [a,b] 2 = false := by decide +kernel

end Musiclib.Meter

namespace Musiclib.Transformational.Serialism

structure Cycle (α : Type) where
  size : ℕ
  pos : 0 < size
  table : Fin size ↪ α

variable {α β : Type}

def Cycle.play (s : Cycle α) (n : ℕ) := s.table ⟨n % s.size,Nat.mod_lt _ s.pos⟩

abbrev Period (f : ℕ → α) (k : ℕ) := ∀ n, f (n + k) = f n

theorem period_iff (s : Cycle α) (k : ℕ) : Period s.play k ↔ s.size ∣ k := by
  constructor
  · intro h
    have hz := congrArg Fin.val (s.table.injective (h 0))
    simpa [Nat.dvd_iff_mod_eq_zero] using hz
  · intro h n
    apply s.table.injective.eq_iff.mpr
    apply Fin.ext
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd h]

def together (a : Cycle α) (b : Cycle β) (n : ℕ) := (a.play n,b.play n)

theorem joint_period (a : Cycle α) (b : Cycle β) (k : ℕ) :
    Period (together a b) k ↔ Nat.lcm a.size b.size ∣ k := by
  constructor
  · intro h
    exact Nat.lcm_dvd ((period_iff a k).mp (fun n ↦ congrArg Prod.fst (h n)))
      ((period_iff b k).mp (fun n ↦ congrArg Prod.snd (h n)))
  · intro h n
    exact Prod.ext ((period_iff a k).mpr ((Nat.dvd_lcm_left _ _).trans h) n)
      ((period_iff b k).mpr ((Nat.dvd_lcm_right _ _).trans h) n)

theorem minimum (a : Cycle α) (b : Cycle β) :
    IsLeast {k : ℕ | 0 < k ∧ Period (together a b) k} (Nat.lcm a.size b.size) := by
  refine ⟨⟨Nat.lcm_pos a.pos b.pos,(joint_period _ _ _).mpr dvd_rfl⟩,?_⟩
  exact fun k hk ↦ Nat.le_of_dvd hk.1 ((joint_period _ _ _).mp hk.2)

def segment (f : ℕ → α) (offset : ℕ) (sizes : List ℕ) : List (List α) :=
  match sizes with
  | [] => []
  | n :: ns => (List.range n).map (fun i ↦ f (offset + i)) :: segment f (offset + n) ns

def identityCycle (n : ℕ) (h : 0 < n) : Cycle (Fin n) := ⟨n,h,Function.Embedding.refl _⟩

theorem staggered :
    let a := identityCycle 3 (by decide)
    let b := identityCycle 4 (by decide)
    Period (together a b) 12 ∧ ¬ Period (together a b) 6 ∧
    segment a.play 1 [2,3] = [[1,2],[0,1,2]] := by
  dsimp only
  rw [joint_period,joint_period]
  decide +kernel

end Musiclib.Transformational.Serialism
