import Math.Global.Lu

namespace Musiclib.Global.Chinese.Zheng

open Repertory

private def seven : Fin 5 → Fin 7 := ![0,1,2,4,5]

def degree : (r : Repertory) → Fin 5 → Fin r.size
  | .five => id
  | .qing | .yayue | .yanyue => seven

def names (r : Repertory) := List.ofFn fun k ↦ functionName (r.notes k)

theorem table_names :
    names .five = ["宫","商","角","徵","羽"] ∧
    names .qing = ["宫","商","角","清角","徵","羽","变宫"] ∧
    names .yayue = ["宫","商","角","变徵","徵","羽","变宫"] ∧
    names .yanyue = ["宫","商","角","清角","徵","羽","闰"] := by decide +kernel

theorem run (g : Lu) : g + yan 6 = g + pentatonic 4 + 1 ∧
    g + yan 6 = g - 2 ∧ functionName (g + yan 6 - g) = "闰" := by
  rw [add_sub_cancel_left, add_assoc, sub_eq_add_neg, add_right_inj, add_right_inj]
  decide +kernel

theorem degree_note (r : Repertory) : ∀ i, r.notes (degree r i) = pentatonic i := by
  cases r <;> decide +kernel

theorem unique_degree (r : Repertory) : Function.Injective r.notes := by
  unfold Function.Injective
  cases r <;> decide +kernel

def place (r : Repertory) (m : Mode 5) : Mode r.size := (m.1, degree r m.2)

theorem placed_tonic (r : Repertory) (m : Mode 5) :
    tonic r.notes (place r m) = m.1 + pentatonic m.2 := by
  simp [tonic, place, degree_note]

theorem placed_shift (r : Repertory) (m : Mode 5) (t : Lu) :
    place r (rotate t m) = rotate t (place r m) := rfl

theorem same_gong (r s : Repertory) (g : Lu) (i j : Fin 5) :
    tonic r.notes (place r (g,i)) = tonic s.notes (place s (g,j)) ↔ i = j := by
  rw [placed_tonic, placed_tonic]
  exact (add_right_inj g).trans (unique_degree .five).eq_iff

theorem recover_gong (r : Repertory) (z : Lu) (i : Fin 5) :
    ∃! g : Lu, tonic r.notes (place r (g,i)) = z := by
  refine ⟨z - pentatonic i, by simp [placed_tonic], fun g hg ↦ ?_⟩
  apply eq_sub_iff_add_eq.mpr
  exact (placed_tonic r (g,i)).symm.trans hg

abbrev Valid (r : Repertory) (m : Mode r.size) :=
  tonic r.notes m ∈ collection pentatonic m.1

theorem valid_iff (r : Repertory) (m : Mode r.size) :
    Valid r m ↔ ∃! p : Mode 5, place r p = m := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have e : place r (m.1,i) = m := by
      apply Prod.ext
      · rfl
      apply unique_degree r
      exact (degree_note r i).trans (add_left_cancel hi)
    refine ⟨(m.1,i), e, fun p hp ↦ ?_⟩
    have eq := hp.trans e.symm
    have hg : p.1 = m.1 := congrArg Prod.fst eq
    apply Prod.ext hg
    have hd : degree r p.2 = degree r i := congrArg Prod.snd eq
    apply unique_degree .five
    exact (degree_note r p.2).symm.trans ((congrArg r.notes hd).trans (degree_note r i))
  · rintro ⟨p, rfl, _⟩
    exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, (placed_tonic r p).symm⟩

theorem valid_count (r : Repertory) : Fintype.card {m // Valid r m} = 60 := by
  let f : Mode 5 → {m // Valid r m} := fun p ↦
    ⟨place r p, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, (placed_tonic r p).symm⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact ((valid_iff r (place r q)).mp (f q).property).unique (congrArg Subtype.val h) rfl
    · intro m
      obtain ⟨p,hp,_⟩ := (valid_iff r m.val).mp m.property
      exact ⟨p, Subtype.ext hp⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans counts.1

theorem same_set_other_tonic (r s : Repertory) (m p : Mode 5) :
    (collection r.notes m.1 = collection s.notes p.1 ∧
      tonic r.notes (place r m) ≠ tonic s.notes (place s p)) ↔
    r.size = s.size ∧ m.1 - p.1 = r.offset - s.offset ∧
      r.offset + pentatonic m.2 ≠ s.offset + pentatonic p.2 := by
  simpa only [place, degree_note] using r.different_tonic s (place r m) (place s p)

theorem run_excluded (g : Lu) :
    g + yan 6 ∈ collection yan g ∧ ¬ Valid .yanyue (g,(6 : Fin 7)) := by
  refine ⟨Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact (by decide +kernel : ∀ j, pentatonic j ≠ yan 6) i (add_left_cancel hi)

end Musiclib.Global.Chinese.Zheng
