import Math.Meter.LayerFamily
import Syntax.Traditions.Ensembles

namespace Musiclib.Syntax.Traditions.VoiceCycles
open Musiclib.Meter Pulse Ensembles

variable {n : ℕ} [NeZero n]

namespace Timeline

def layers (a : ℤ) (i : ZMod 12) : List Grid :=
  [⟨12, a + i.val, by decide⟩, ⟨3, a, by decide⟩, ⟨2, a, by decide⟩]

theorem compatible_stroke (a : ℤ) (i : ZMod 12) :
    (∃ t, Joint (layers a i) t) ↔ i.val % 6 = 0 := by
  simp only [Joint, layers, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Grid.Hit, Nat.cast_ofNat]
  constructor
  · rintro ⟨t, h₁, h₂, h₃⟩
    omega
  · intro h
    exact ⟨a + i.val, by omega, by omega, by omega⟩

theorem coincidence (a t : ℤ) :
    (∃ i ∈ WestAfrica.bell, Joint (layers a i) t) ↔ (12 : ℤ) ∣ t - a := by
  have start : Joint (layers a 0) a := by simp [Joint, layers, Grid.Hit]
  have h : Joint (layers a 0) t ↔ (12 : ℤ) ∣ t - a := by
    rw [joint_solutions start, show cycleLength (layers a 0) = 12 by
      change Nat.lcm 12 (Nat.lcm 3 (Nat.lcm 2 1)) = 12
      decide]
    norm_num
  refine ⟨?_, fun e ↦ ⟨0, by decide, h.mpr e⟩⟩
  rintro ⟨i, hi, he⟩
  have only : ∀ j ∈ WestAfrica.bell, j.val % 6 = 0 → j = 0 := by decide +kernel
  obtain rfl := only i hi ((compatible_stroke a i).mp ⟨t, he⟩)
  exact h.mp he

end Timeline

namespace Response

variable {ι : Type}

def sing (lead : Pattern n) (shifts : ι → ZMod n) := fun i ↦ rotate (shifts i) lead

theorem same (p : Pattern n) (f g : ι → ZMod n) :
    sing p f = sing p g ↔ ∀ i, f i - g i ∈ stabilizer p := by
  rw [funext_iff]
  simp only [sing, phase]

theorem unique (p : Pattern n) (allowed : Set (ι → ZMod n)) :
    (∀ q, (∃ f ∈ allowed, sing p f = q) → ∃! f, f ∈ allowed ∧ sing p f = q) ↔
    ∀ f ∈ allowed, ∀ g ∈ allowed, (∀ i, f i - g i ∈ stabilizer p) → f = g := by
  constructor
  · intro h f hf g hg he
    exact (h (sing p g) ⟨g, hg, rfl⟩).unique ⟨hf, (same p f g).mpr he⟩ ⟨hg, rfl⟩
  rintro h _ ⟨f, hf, rfl⟩
  exact ⟨f, ⟨hf, rfl⟩, fun g hg ↦ h g hg.1 f hf ((same p g f).mp hg.2)⟩

omit [NeZero n] in
theorem attack (p : Pattern n) (f : ι → ZMod n) (i : ι) (t : ZMod n) :
    t ∈ sing p f i ↔ ∃! j, j ∈ p ∧ j + f i = t := by
  rw [sing, rotate, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, ⟨hj, rfl⟩, fun k hk ↦ add_right_cancel hk.2⟩
  · rintro ⟨j, hj, _⟩
    exact ⟨j, hj⟩

theorem ambiguous :
    let f : Bool → ZMod 12 := fun _ ↦ 0
    let g : Bool → ZMod 12 := fun b ↦ if b then 3 else 0
    f ≠ g ∧ sing WestAfrica.mainBeats f = sing WestAfrica.mainBeats g ∧
      sing WestAfrica.bell f ≠ sing WestAfrica.bell g := by
  dsimp only
  simp only [ne_eq, same]
  exact ⟨fun e ↦ absurd (congrFun e true) (by decide), by decide +kernel,
    fun h ↦ absurd (h true) (by decide +kernel)⟩

end Response

namespace Aka

def lowA : Pattern 12 := {6, 7, 8, 9, 10, 11}
abbrev Lead (p : Pattern 12) := 0 ∈ p ∧ 11 ∉ p

theorem fixed (p : Pattern 12) (d : ZMod 12) :
    (rotate d p, rotate d lowA) = (p, lowA) ↔ d = 0 := by
  have h : stabilizer lowA = {0} := by decide +kernel
  constructor
  · intro e
    have hr : rotate d lowA = lowA := (Prod.mk.inj e).2
    have hd : d ∈ stabilizer lowA := by simp [stabilizer, hr]
    simpa [h] using hd
  · intro e
    simp [e, rotate]

theorem labels (p : Pattern 12) (hp : Lead p) (d : ZMod 12) :
    (rotate d p, rotate d lowA) = (lowA, p) ↔ d = 6 ∧ p = {0, 1, 2, 3, 4, 5} := by
  constructor
  case mpr => rintro ⟨rfl, rfl⟩; decide +kernel
  intro e
  obtain ⟨he, hx⟩ := Prod.mk.inj e
  rw [← hx] at he
  have shifts : ∀ k : ZMod 12, rotate k (rotate k lowA) = lowA → k = 0 ∨ k = 6 := by
    decide +kernel
  rcases shifts d he with rfl | rfl
  · rw [← hx] at hp
    exact absurd hp (by decide +kernel)
  · rw [← hx]
    decide +kernel

end Aka

namespace Bagana

def tezeta (raised : Bool) : Fin 5 → ℤ := ![if raised then 5 else 4, 0, 2, 9, 7]
def anchihoye : Fin 5 → ℤ := ![5, 0, 1, 9, 6]

def line (p : Fin 5 → ℤ) (t : ℤ) (f : List (Fin 5)) := f.map fun i ↦ p i + t

theorem shift (p : Fin 5 → ℤ) (t d : ℤ) (f : List (Fin 5)) :
    line p (t + d) f = (line p t f).map (· + d) := by
  simp [line, Function.comp_def, add_assoc]

theorem swap (p : Fin 5 → ℤ) (t : ℤ) (i j : Fin 5) (h : Function.Injective p) :
    (p i + t, p j + t) = (p j + t, p i + t) ↔ i = j := by
  exact ⟨fun e ↦ h (add_right_cancel (Prod.mk.inj e).1), by rintro rfl; rfl⟩

theorem tuning (b : Bool) : Function.Injective (tezeta b) ∧ Function.Injective anchihoye ∧
    ¬ ∃ d : ℤ, ∀ i, tezeta b i + d = anchihoye i := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Function.Injective
    cases b <;> decide +kernel
  · unfold Function.Injective
    decide +kernel
  · rintro ⟨d, hd⟩
    have h₁ : 0 + d = 0 := hd 1
    have h₂ : 2 + d = 1 := hd 2
    omega

theorem example_line : line (tezeta false) 0 [1, 2, 0, 4, 3] = [0, 2, 4, 7, 9] ∧
    line (tezeta true) 0 [1, 2, 0, 4, 3] = [0, 2, 5, 7, 9] ∧
    line anchihoye 0 [1, 2, 0, 4, 3] = [0, 1, 5, 6, 9] := by decide +kernel

def table (b : Bool) (bati ambassel : Fin 5 ↪ ℤ) : Kinit → Fin 5 ↪ ℤ
  | .tizita => ⟨tezeta b, (tuning b).1⟩
  | .bati => bati
  | .ambassel => ambassel
  | .anchiHoye => ⟨anchihoye, (tuning b).2.1⟩

theorem distinction (b : Bool) (x y : Fin 5 ↪ ℤ) (t u : ℤ) :
    let p := pitchesAt (table b x y) .tizita t
    let q := pitchesAt (table b x y) .anchiHoye u
    p 2 - p 1 = 2 ∧ q 2 - q 1 = 1 ∧ p ≠ q := by
  dsimp only
  have hp : pitchesAt (table b x y) .tizita t 2 -
      pitchesAt (table b x y) .tizita t 1 = 2 := by
    change (t + 2) - (t + 0) = 2
    omega
  have hq : pitchesAt (table b x y) .anchiHoye u 2 -
      pitchesAt (table b x y) .anchiHoye u 1 = 1 := by
    change (u + 1) - (u + 0) = 1
    omega
  exact ⟨hp, hq, fun e ↦ by rw [e, hq] at hp; contradiction⟩

def stringNumber : Fin 6 → ℕ := ![1, 3, 4, 6, 8, 10]
def finger : Fin 6 → Fin 5 := ![0, 1, 1, 2, 3, 4]

theorem strings (a : Fin 5 ↪ ℤ) (t d : ℤ) (i j : Fin 6) :
    (a (finger i) + (t + d), a (finger j) + (t + d)) =
      (a (finger j) + t + d, a (finger i) + t + d) ↔
    i = j ∨ (stringNumber i, stringNumber j) = (3, 4) ∨
      (stringNumber i, stringNumber j) = (4, 3) := by
  rw [add_assoc (a (finger j)), add_assoc (a (finger i)), swap a _ _ _ a.injective]
  revert i j
  decide +kernel

theorem krar :
    ([0, 2, 4, 7, 9, 12] : List ℤ).map (fun i ↦ i % 12) =
      line (tezeta false) 0 [1, 2, 0, 4, 3, 1] := by decide +kernel

end Bagana

namespace Shumba

def roots : List ℕ := [3, 5, 1, 3, 6, 1, 4, 6, 2, 4, 5, 7]
def left : Pattern 6 := {0, 1, 3, 4}
def right : Pattern 6 := {1, 3, 5}
def followLeft : Pattern 6 := {1, 2, 4, 5}
def followRight : Pattern 6 := {0, 2, 4}
def hosho : Pattern 6 := {1, 4}
def lead : Pattern 6 := {0, 3}
def follow : Pattern 6 := {1, 4}

theorem origin : (∀ i : Fin 12, roots.rotate i.val = roots ↔ i.val = 0) ∧
    (∀ d, (rotate d left, rotate d right) = (left, right) ↔ d = 0) ∧
    (∀ d, rotate d left ≠ right) := by decide +kernel

theorem bass : (∀ d, rotate d lead = follow ↔ d = 1 ∨ d = 4) ∧
    (∀ d, rotate d follow = lead ↔ d = 2 ∨ d = 5) := by decide +kernel

theorem page239 : rotate 1 left = followLeft ∧ rotate 1 right = followRight ∧
    left ∩ followLeft = hosho ∧ left ∪ followLeft = Finset.univ ∧
    right ∩ followRight = ∅ ∧ right ∪ followRight = Finset.univ := by decide +kernel

theorem periods : stabilizer left = {0, 3} ∧ stabilizer right = {0, 2, 4} ∧
    stabilizer followLeft = {0, 3} ∧ stabilizer followRight = {0, 2, 4} ∧
    stabilizer left ∩ stabilizer right = {0} := by decide +kernel

abbrev Interlock (d : ZMod 6) :=
  left ∪ rotate d left = Finset.univ ∧
  right ∩ rotate d right = ∅ ∧ right ∪ rotate d right = Finset.univ

theorem recover :
    (∀ d, Interlock d ↔ d = 1 ∨ d = 5) ∧
    (∀ d, Interlock d ∧ left ∩ rotate d left = hosho ↔ d = 1) ∧
    (∀ d, (rotate d left, rotate d right) = (followLeft, followRight) ↔ d = 1) ∧
    (∀ d, (rotate d followLeft, rotate d followRight) = (left, right) ↔ d = 5) := by
  decide +kernel

theorem right_phase :
    (∀ d, rotate d left = left ∧ rotate d right = followRight ↔ d = 3) ∧
    hosho ∩ right = {1} ∧ hosho ∩ followRight = {4} := by decide +kernel

end Shumba
end Musiclib.Syntax.Traditions.VoiceCycles
