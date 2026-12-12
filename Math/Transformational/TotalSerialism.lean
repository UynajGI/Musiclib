import Math.Transformational.Serialism
import Core.Time
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Algebra.Order.Ring.NNRat

/-! # 四个独立序列的同步与投影 -/

namespace Musiclib.Transformational.Serialism
open Musiclib.Core Musiclib.Math.SetTheory

structure Series (α : Type*) where
  table : Fin 12 ↪ α
  order : Equiv.Perm (Fin 12)

def Series.atTime {α : Type*} (s : Series α) (i : Fin 12) := s.table (s.order i)

theorem Series.no_repeat {α : Type*} (s : Series α) : Function.Injective s.atTime :=
  s.table.injective.comp s.order.injective

theorem Series.once {α : Type*} (s : Series α) (k : Fin 12) :
    ∃! i, s.atTime i = s.table k := by
  refine ⟨s.order.symm k, by simp [atTime], ?_⟩
  intro j hj
  exact s.order.injective ((s.table.injective hj).trans (s.order.apply_symm_apply k).symm)

def Series.reorder {α : Type*} (s : Series α) (π : Equiv.Perm (Fin 12)) : Series α :=
  ⟨s.table, π.trans s.order⟩

structure Plan (Timbre : Type) where
  pitch : ToneRow
  rhythm : Series Duration
  positive : ∀ i, 0 < rhythm.table i
  intensity : Series (Fin 127)
  color : Series Timbre

structure Attack (Timbre : Type) where
  pc : PitchClass12
  duration : Duration
  velocity : ℕ
  color : Timbre
  deriving DecidableEq

namespace Plan
variable {Timbre : Type} (p : Plan Timbre)

def event (i : Fin 12) : Attack Timbre :=
  ⟨p.pitch i, p.rhythm.atTime i, (p.intensity.atTime i).val + 1, p.color.atTime i⟩

theorem playable_parameters (i : Fin 12) :
    0 < (p.event i).duration ∧ 1 ≤ (p.event i).velocity ∧ (p.event i).velocity ≤ 127 := by
  refine ⟨p.positive _, Nat.succ_pos _, ?_⟩
  exact (p.intensity.atTime i).isLt

theorem all_coordinates_differ {i j : Fin 12} (h : i ≠ j) :
    (p.event i).pc ≠ (p.event j).pc ∧ (p.event i).duration ≠ (p.event j).duration ∧
    (p.event i).velocity ≠ (p.event j).velocity ∧ (p.event i).color ≠ (p.event j).color := by
  exact ⟨p.pitch.injective.ne h, p.rhythm.no_repeat.ne h,
    fun he ↦ h (p.intensity.no_repeat (Fin.ext (Nat.succ.inj he))), p.color.no_repeat.ne h⟩

def permute (form : V4) (d v c : Equiv.Perm (Fin 12)) : Plan Timbre where
  pitch := transform form p.pitch
  rhythm := p.rhythm.reorder d
  positive := p.positive
  intensity := p.intensity.reorder v
  color := p.color.reorder c

theorem independent (g : V4) (d v c : Equiv.Perm (Fin 12)) (i : Fin 12) :
    (p.permute g d v c).event i =
      ⟨transform g p.pitch i, (p.event (d i)).duration,
        (p.event (v i)).velocity, (p.event (c i)).color⟩ := rfl

def total := ∑ i : Fin 12, (p.event i).duration

theorem duration_invariant (g : V4) (d v c : Equiv.Perm (Fin 12)) :
    (p.permute g d v c).total = p.total :=
  Equiv.sum_comp d (fun i ↦ (p.event i).duration)

def voice (spell : PitchClass12 → SpelledPitch) : Voice :=
  ⟨List.ofFn fun i : Fin 12 ↦ .note (spell (p.pitch i)) (p.rhythm.atTime i)⟩

theorem at_index (spell : PitchClass12 → SpelledPitch)
    (faithful : ∀ x, (spell x).pitchClass = x) (i : Fin 12) :
    ∃ x, (p.voice spell).events[i.val]? = some (.note x (p.event i).duration) ∧
      x.pitchClass = (p.event i).pc := by
  refine ⟨spell (p.pitch i), ?_, faithful _⟩
  simp only [voice, List.getElem?_ofFn, i.isLt, dite_true, Fin.eta, event]

end Plan

def study : Plan (Fin 12) where
  pitch := exampleRow
  rhythm := ⟨⟨fun i ↦ (i.val + 1 : Duration), by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel h⟩, Equiv.refl _⟩
  positive i := by
    change (0 : Duration) < (i.val : Duration) + 1
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  intensity := ⟨⟨fun i ↦ ⟨10 * i.val + 8, by omega⟩, by
    intro i j h
    have he : 10 * i.val + 8 = 10 * j.val + 8 := congrArg Fin.val h
    exact Fin.ext (by omega)⟩, Fin.revPerm⟩
  color := ⟨Function.Embedding.refl _, Equiv.refl _⟩

theorem separate_retrogrades :
    (study.permute RI Fin.revPerm 1 1).event 0 = ⟨6, 12, 119, 0⟩ ∧
    (study.permute RI 1 1 1).event 0 ≠ (study.permute RI Fin.revPerm 1 1).event 0 := by
  decide +kernel

end Musiclib.Transformational.Serialism
