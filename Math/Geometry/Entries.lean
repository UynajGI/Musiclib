import Math.Geometry.VoiceLeading

namespace Musiclib.Math.Geometry.VoiceLeading.Entries
open scoped ENNReal NNReal
noncomputable section

abbrev Pairing (n m : ℕ) := {s : Finset (Fin n × Fin m) //
  Set.InjOn Prod.fst (↑s : Set (Fin n × Fin m)) ∧
  Set.InjOn Prod.snd (↑s : Set (Fin n × Fin m))}

variable {n m : ℕ}

def reset (n m : ℕ) : Pairing n m := ⟨∅,by simp⟩

def exits (q : Pairing n m) := (q.val.image Prod.fst)ᶜ

def entries (q : Pairing n m) := (q.val.image Prod.snd)ᶜ

theorem counts (q : Pairing n m) : (exits q).card = n - q.val.card ∧
    (entries q).card = m - q.val.card := by
  rw [exits,entries,Finset.card_compl,Finset.card_compl,
    Finset.card_image_of_injOn q.property.1, Finset.card_image_of_injOn q.property.2,
    Fintype.card_fin, Fintype.card_fin]
  exact ⟨rfl,rfl⟩

theorem capacity (q : Pairing n m) : q.val.card ≤ n ∧ q.val.card ≤ m := by
  have h := Finset.card_le_univ (q.val.image Prod.fst)
  have k := Finset.card_le_univ (q.val.image Prod.snd)
  rw [Finset.card_image_of_injOn q.property.1, Fintype.card_fin] at h
  rw [Finset.card_image_of_injOn q.property.2, Fintype.card_fin] at k
  exact ⟨h,k⟩

def charge (x : Voicing n 1) (y : Voicing m 1) (leave enter : ℝ≥0) (q : Pairing n m) : ℝ :=
  (∑ ij ∈ q.val, dist (x ij.1) (y ij.2)) +
    (exits q).card * (leave : ℝ) + (entries q).card * (enter : ℝ)

theorem unavoidable (x : Voicing n 1) (y : Voicing m 1) (leave enter : ℝ≥0) (q : Pairing n m) :
    ((n-m : ℕ) : ℝ) * (leave : ℝ) + ((m-n : ℕ) : ℝ) * (enter : ℝ) ≤ charge x y leave enter q := by
  have cap := capacity q
  have left : n-m ≤ (exits q).card := by rw [(counts q).1]; omega
  have right : m-n ≤ (entries q).card := by rw [(counts q).2]; omega
  unfold charge
  exact add_le_add (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr left) leave.property))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr right) enter.property)

theorem minimizer (x : Voicing n 1) (y : Voicing m 1) (leave enter : ℝ≥0) :
    ∃ q, ∀ r, charge x y leave enter q ≤ charge x y leave enter r := by
  classical
  let _ := Fintype.ofFinite (Pairing n m)
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ (charge x y leave enter)
    ⟨reset n m,Finset.mem_univ _⟩
  exact ⟨q,fun r ↦ hq r (Finset.mem_univ _)⟩

def allVoices (e : Equiv.Perm (Fin n)) : Pairing n n := by
  refine ⟨Finset.univ.image (fun i ↦ (i,e i)),?_,?_⟩
  · intro a ha b hb h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    change i = j at h
    rw [h]
  intro a ha b hb h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  change e i = e j at h
  rw [e.injective h]

theorem agrees (x y : Voicing n 1) (leave enter : ℝ≥0) (e : Equiv.Perm (Fin n)) :
    charge x y leave enter (allVoices e) = dist x (reorder e y) := by
  have inj : Function.Injective (fun i ↦ (i,e i)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [charge,(counts _).1,(counts _).2,sum_dist]
  change (∑ ij ∈ Finset.univ.image (fun i ↦ (i,e i)), dist (x ij.1) (y ij.2)) +
    ((n - (Finset.univ.image (fun i ↦ (i,e i))).card : ℕ) : ℝ) * leave +
    ((n - (Finset.univ.image (fun i ↦ (i,e i))).card : ℕ) : ℝ) * enter = _
  rw [Finset.sum_image inj.injOn, Finset.card_image_of_injective _ inj]
  simp [reorder]

theorem empty_source (x : Voicing 0 1) (y : Voicing m 1) (leave enter : ℝ≥0) (q : Pairing 0 m) :
    charge x y leave enter q = m * (enter : ℝ) := by
  have none : q.val = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (capacity q).1)
  rw [charge,(counts _).1,(counts _).2,none]
  simp

theorem empty_target (x : Voicing n 1) (y : Voicing 0 1) (leave enter : ℝ≥0) (q : Pairing n 0) :
    charge x y leave enter q = n * (leave : ℝ) := by
  have none : q.val = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (capacity q).2)
  rw [charge,(counts _).1,(counts _).2,none]
  simp

theorem single (x y : Voicing 1 1) (leave enter : ℝ≥0) :
    IsLeast (Set.range (charge x y leave enter))
      (min (dist (x 0) (y 0)) ((leave : ℝ) + enter)) := by
  have empty : charge x y leave enter (reset 1 1) = (leave : ℝ) + enter := by
    rw [charge,(counts _).1,(counts _).2]
    simp [reset]
  have same : charge x y leave enter (allVoices (Equiv.refl _)) = dist (x 0) (y 0) := by
    rw [agrees,sum_dist]
    simp
  constructor
  · rcases min_choice (dist (x 0) (y 0)) ((leave : ℝ) + enter) with h | h
    · exact ⟨_,same.trans h.symm⟩
    exact ⟨_,empty.trans h.symm⟩
  rintro _ ⟨q,rfl⟩
  rcases q.val.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · have eq : q = reset 1 1 := Subtype.ext he
    rw [eq,empty]
    exact min_le_right _ _
  have only : q.val = {(0,0)} := by
    ext ij
    rw [Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim _ _,fun _ ↦ Subsingleton.elim a ij ▸ ha⟩
  rw [charge,(counts _).1,(counts _).2,only]
  simpa using min_le_left (dist (x 0) (y 0)) ((leave : ℝ) + enter)

end
end Musiclib.Math.Geometry.VoiceLeading.Entries
