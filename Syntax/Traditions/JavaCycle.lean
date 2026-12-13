import Syntax.Traditions.Ensembles

namespace Musiclib.Syntax.Traditions.JavaCycle
open Musiclib.Global.Gamelan Ensembles

abbrev HasKey (p : Pathet) (i : Fin 7) := i.val + 1 ∈ keys p

abbrev Sounds (t : Tuning 7) (p : Pathet) (x : ℕ) :=
  ∃ i : Fin 7, HasKey p i ∧ t.cents i = x

private theorem key_iff (t : Tuning 7) (p : Pathet) (i : Fin 7) :
    Sounds t p (t.cents i) ↔ HasKey p i := by
  have mono : StrictMono t.cents := fun _ _ h ↦ t.ordered _ _ h
  constructor
  · rintro ⟨j, hj, he⟩
    exact mono.injective he ▸ hj
  exact fun h ↦ ⟨i, h, rfl⟩

theorem common (t : Tuning 7) (i : Fin 7) :
    (∀ p, Sounds t p (t.cents i)) ↔ i.val + 1 ∈ ({2, 3, 5, 6} : Finset ℕ) := by
  simp only [key_iff]
  have h := shared_keys {i.val + 1}
  simp only [Finset.singleton_subset_iff] at h
  exact ⟨fun f ↦ h.mp ⟨f .lima, f .nem, f .barang⟩, fun e p ↦ by
    obtain ⟨hl, hn, hb⟩ := h.mpr e
    cases p <;> assumption⟩

theorem indistinguishable (t : Tuning 7) (x : ℕ) :
    Sounds t .lima x ↔ Sounds t .nem x := Iff.rfl

theorem instrument (s : Finset ℕ) :
    (∃ p : Pathet, s ⊆ keys p) ↔ s ⊆ {1, 2, 3, 5, 6, 7} ∧ ¬(1 ∈ s ∧ 7 ∈ s) := by
  have hu : keys .lima ∪ keys .barang = {1, 2, 3, 5, 6, 7} := by decide
  rw [← hu]
  constructor
  · rintro ⟨p, h⟩
    refine ⟨h.trans ?_, fun e ↦ ?_⟩
    · cases p <;> decide +kernel
    · have pair : 1 ∈ keys p ∧ 7 ∈ keys p := ⟨h e.1, h e.2⟩
      cases p <;> exact absurd pair (by decide +kernel)
  · rintro ⟨h, hnot⟩
    by_cases one : 1 ∈ s
    · refine ⟨.lima, fun i hi ↦ ?_⟩
      have m := h hi
      have ne : i ≠ 7 := fun e ↦ hnot ⟨one, e ▸ hi⟩
      simp [keys] at m ⊢
      tauto
    · refine ⟨.barang, fun i hi ↦ ?_⟩
      have m := h hi
      have ne : i ≠ 1 := fun e ↦ one (e ▸ hi)
      simp [keys] at m ⊢
      tauto

theorem measured : Sounds pelog .barang 1098 ∧ ¬ Sounds pelog .nem 1098 ∧
    ¬ Sounds pelog .lima 575 ∧ pelog.cents 3 = 575 := by
  change Sounds pelog .barang (pelog.cents 6) ∧ ¬ Sounds pelog .nem (pelog.cents 6) ∧
    ¬ Sounds pelog .lima (pelog.cents 3) ∧ pelog.cents 3 = 575
  simp only [key_iff]
  decide +kernel

structure Gongan where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  positive : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d

namespace Gongan

def kenong (g : Gongan) := [g.a, g.b, g.c, g.d].scanl (· + ·) 0
def total (g : Gongan) := g.a + g.b + g.c + g.d

def refine (g : Gongan) (k : ℕ) (hk : 0 < k) : Gongan :=
  ⟨g.a*k, g.b*k, g.c*k, g.d*k, by
    obtain ⟨a, b, c, d⟩ := g.positive
    exact ⟨Nat.mul_pos a hk, Nat.mul_pos b hk, Nat.mul_pos c hk, Nat.mul_pos d hk⟩⟩

abbrev Balungan (g : Gongan) (k x : ℕ) := ∃ j ≤ g.total, j * k = x

theorem skeleton (g : Gongan) {k : ℕ} (hk : 0 < k) (x : ℕ) :
    g.Balungan k x ↔ x ≤ (g.refine k hk).total ∧ k ∣ x := by
  have ht : (g.refine k hk).total = g.total * k := by simp [total, refine, add_mul]
  rw [ht]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.mul_le_mul_right _ hj, dvd_mul_left _ _⟩
  · rintro ⟨h, j, rfl⟩
    rw [Nat.mul_comm k j] at h ⊢
    exact ⟨j, le_of_not_gt (fun e ↦ h.not_gt (Nat.mul_lt_mul_of_pos_right e hk)), rfl⟩

theorem kenong_iff (g : Gongan) {k : ℕ} (hk : 0 < k) (x : ℕ) :
    x ∈ (g.refine k hk).kenong ↔ ∃ j ∈ g.kenong, j * k = x := by
  have h : g.kenong.map (· * k) = (g.refine k hk).kenong := gong _ _ _ _ _
  rw [← h, List.mem_map]

theorem kenong_origin (g : Gongan) {k : ℕ} (hk : 0 < k) {x : ℕ}
    (hx : x ∈ (g.refine k hk).kenong) :
    g.Balungan k x ∧ ∃! j, j ∈ g.kenong ∧ j * k = x := by
  obtain ⟨j, hj, rfl⟩ := (g.kenong_iff hk x).mp hx
  refine ⟨⟨j, ?_, rfl⟩, j, ⟨hj, rfl⟩, fun _ h ↦ Nat.eq_of_mul_eq_mul_right hk h.2⟩
  simp [kenong, List.scanl] at hj
  unfold total
  omega

theorem extra (g : Gongan) {k : ℕ} (hk : 1 < k) :
    1 ≤ (g.refine k (by omega)).total ∧ ¬ g.Balungan k 1 := by
  rw [g.skeleton (by omega : 0 < k)]
  have ha := Nat.mul_pos g.positive.1 (by omega : 0 < k)
  simp only [total, refine, Nat.dvd_one]
  omega

end Gongan
end Musiclib.Syntax.Traditions.JavaCycle
