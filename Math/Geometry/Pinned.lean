import Math.Geometry.Paths

namespace Musiclib.Math.Geometry.VoiceLeading.Paths.Example
open scoped ENNReal
noncomputable section

abbrev PC := AddCircle (12 : ℝ)

def x : Frame 2 := ![0,4]
def y : Frame 2 := ![1,5]
def z : Frame 2 := ![1,-1]
def straight : Order 2 := Equiv.refl _
def swap : Order 2 := Equiv.swap 0 1

def trip (e f : Order 2) : Steps 2 := [(y,e),(z,f)]

private theorem pair_cost (a b : Frame 2) (e : Order 2) : segment ∞ a b e =
    max (dist (a 0 : PC) (b (e 0))) (dist (a 1 : PC) (b (e 1))) := by
  apply le_antisymm
  · rw [segment, PiLp.dist_eq_iSup]
    apply ciSup_le
    intro i
    fin_cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  exact max_le (PiLp.dist_apply_le (pitchClasses ∞ a) (reorder e (pitchClasses ∞ b)) 0)
    (PiLp.dist_apply_le (pitchClasses ∞ a) (reorder e (pitchClasses ∞ b)) 1)

private theorem short (u v : ℝ) (h : |u-v| ≤ 6) : dist (u : PC) v = |u-v| := by
  rw [dist_eq_norm_sub, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff 12 (by norm_num)).mpr (by norm_num; exact h)

private theorem options : ∀ e : Order 2, (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  decide +kernel

theorem costs (e : Order 2) :
    segment ∞ x y e = (if e 0 = 0 then 1 else 5) ∧
    segment ∞ y z e = (if e 0 = 0 then 6 else 4) := by
  rw [pair_cost,pair_cost]
  rcases options e with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · change max (dist ((0:ℝ) : PC) (1:ℝ)) (dist ((4:ℝ) : PC) (5:ℝ)) = 1 ∧
      max (dist ((1:ℝ) : PC) (1:ℝ)) (dist ((5:ℝ) : PC) (-1:ℝ)) = 6
    rw [short 0 1 (by norm_num), short 4 5 (by norm_num), short 1 1 (by norm_num),
      short 5 (-1) (by norm_num)]
    norm_num
  change max (dist ((0:ℝ) : PC) (5:ℝ)) (dist ((4:ℝ) : PC) (1:ℝ)) = 5 ∧
    max (dist ((1:ℝ) : PC) (-1:ℝ)) (dist ((5:ℝ) : PC) (1:ℝ)) = 4
  rw [short 0 5 (by norm_num), short 4 1 (by norm_num), short 1 (-1) (by norm_num),
    short 5 1 (by norm_num)]
  norm_num

theorem total_cost (e f : Order 2) : total ∞ x straight (trip e f) =
    (if e 0 = 0 then 1 else 5) + (if f 0 = 0 then 6 else 4) := by
  rw [trip,splice (.inl rfl),splice (.inl rfl),total,add_zero,(costs e).1,(costs f).2]

theorem independent : lower ∞ x [y,z] = 5 ∧ total ∞ x straight (trip straight swap) = 5 := by
  have best : total ∞ x straight (trip straight swap) = 5 := by
    rw [total_cost]
    norm_num [straight,swap]
  refine ⟨le_antisymm ((bound (.inl rfl) x straight (trip straight swap)).trans best.le) ?_,best⟩
  rw [lower,lower,lower,add_zero]
  change 5 ≤ segment ∞ x y (matching (pitchClasses ∞ x) (pitchClasses ∞ y)) +
    segment ∞ y z (matching (pitchClasses ∞ y) (pitchClasses ∞ z))
  rw [(costs _).1,(costs _).2]
  split_ifs <;> norm_num

theorem pinned_cost (e f : Order 2) (h : finish straight (trip e f) = straight) :
    total ∞ x straight (trip e f) = (if e 0 = 0 then 7 else 9) := by
  have h0 : f (e 0) = 0 := congrArg (fun a : Order 2 ↦ a 0) h
  rw [total_cost]
  rcases options e with ⟨a,_⟩ | ⟨a,_⟩ <;> rcases options f with ⟨c,d⟩ | ⟨c,d⟩
  · norm_num [a,c]
  · norm_num [a,c] at h0
  · norm_num [a,d] at h0
  norm_num [a,c]

theorem pinned : IsLeast {r | ∃ xs : Steps 2, xs.map Prod.fst = [y,z] ∧
    finish straight xs = straight ∧ total ∞ x straight xs = r} 7 := by
  refine ⟨⟨trip straight straight,rfl,rfl,?_⟩,?_⟩
  · rw [total_cost]
    norm_num [straight]
  rintro _ ⟨xs,hm,hf,rfl⟩
  rcases xs with _ | ⟨⟨a,e⟩,_ | ⟨⟨b,f⟩,rest⟩⟩
  · cases hm
  · cases hm
  simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at hm
  obtain ⟨rfl,rfl,rfl⟩ := hm
  change 7 ≤ total ∞ x straight (trip e f)
  rw [pinned_cost e f hf]
  split <;> norm_num

def parts : Rules 2 :=
  ⟨∅,fun i ↦ if i = 0 then Set.Icc (-1) 1 else Set.Icc 1 5,fun i j ↦ i = 0 ∧ j = 1⟩

theorem ranges : legal parts x straight (trip straight swap) ∧
    ¬ legal parts x straight (trip straight straight) := by
  have two (p : Fin 2 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 := by
    exact ⟨fun h ↦ ⟨h 0,h 1⟩,fun h i ↦ by fin_cases i; exact h.1; exact h.2⟩
  norm_num [legal,Rules.permits,parts,trip,straight,swap,two,x,y,z]

end
end Musiclib.Math.Geometry.VoiceLeading.Paths.Example
