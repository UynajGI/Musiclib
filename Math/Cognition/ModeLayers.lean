import Math.Cognition.TPS

namespace Musiclib.Cognition.TPS

set_option maxHeartbeats 4000000 in
theorem scale_injective (s : State) :
    Function.Injective (fun m ↦ (mixedFrame m s).levels 3) := by
  obtain ⟨k, d⟩ := s
  intro m n
  cases m <;> cases n <;> first | exact fun _ ↦ rfl | revert k d; decide +kernel

theorem mixed_zero_iff (visible : Fin 5 → Bool) (m n : Mode) (s t : State) :
    (mixed visible).distance (m, s) (n, t) = 0 ↔
      s = t ∧ ∀ i, visible i = true →
        (mixedFrame m s).levels i = (mixedFrame n t).levels i := by
  rw [Observation.zero_iff]
  constructor
  · intro h
    refine ⟨congrArg Frame.state h, fun i hi ↦ ?_⟩
    simpa [mixed, hi] using congrArg (fun a : Frame ↦ a.levels i) h
  rintro ⟨rfl, eq⟩
  refine congrArg₂ Frame.mk rfl (funext fun i ↦ ?_)
  cases hi : visible i with
  | false => simp
  | true => simp [eq i hi]

theorem separates_modes_iff (visible : Fin 5 → Bool) :
    (∀ x y, (mixed visible).distance x y = 0 → x = y) ↔ visible 3 = true := by
  constructor
  · intro h
    by_contra omitted
    have e := h (.naturalMinor, ⟨0,0⟩) (.harmonicMinor, ⟨0,0⟩)
      ((mixed_zero_iff _ _ _ _ _).mpr ⟨rfl, fun i hi ↦ hidden_mode.2 i
        (fun he ↦ omitted (he ▸ hi))⟩)
    cases e
  rintro keep ⟨m,s⟩ ⟨n,t⟩ h
  obtain ⟨rfl, eq⟩ := (mixed_zero_iff _ _ _ _ _).mp h
  exact Prod.ext (scale_injective s (eq 3 keep)) rfl

@[instance_reducible] noncomputable def mixedMetric (visible : Fin 5 → Bool)
    (keep : visible 3 = true) :
    MetricSpace (Mode × State) :=
  (mixed visible).metric ((mixed visible).separates_iff.mp ((separates_modes_iff visible).mpr keep))

end Musiclib.Cognition.TPS
