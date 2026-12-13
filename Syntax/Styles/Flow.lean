import Math.Meter.LayerFamily

namespace Musiclib.Syntax.Styles.Flow
open Musiclib.Meter

structure Syllable where
  text : String
  onset : ℤ
  phrase : ℕ
  rhyme : Option ℕ
  accent : Bool
  deriving DecidableEq

def phase (g : Grid) (t : ℤ) := (t-g.phase) % (g.period : ℤ)
def number (g : Grid) (t : ℤ) := (t-g.phase) / (g.period : ℤ)

def rhymes (id : ℕ) (xs : List Syllable) := xs.filter fun x ↦ x.rhyme == some id
def stresses (xs : List Syllable) := xs.filter Syllable.accent

def positions (g : Grid) (xs : List Syllable) := xs.map fun x ↦ phase g x.onset

def count (g : Grid) (i : ℤ) (xs : List Syllable) :=
  (xs.filter fun x ↦ number g x.onset == i).length

abbrev Cross (g : Grid) (x y : Syllable) :=
  x.phrase = y.phrase ∧ number g x.onset < number g y.onset

def carries (g : Grid) : List Syllable → List ℕ
  | x :: y :: xs =>
    if Cross g x y then x.phrase :: carries g (y :: xs) else carries g (y :: xs)
  | _ => []

theorem mem_rhymes (id : ℕ) (xs : List Syllable) (x : Syllable) :
    x ∈ rhymes id xs ↔ x ∈ xs ∧ x.rhyme = some id := by simp [rhymes]

theorem phase_zero (g : Grid) (t : ℤ) : phase g t = 0 ↔ g.Hit t :=
  Int.dvd_iff_emod_eq_zero.symm

theorem crossing_iff (g : Grid) (x y : Syllable) :
    Cross g x y ↔ x.phrase = y.phrase ∧ ∃ t, g.Hit t ∧ x.onset < t ∧ t ≤ y.onset := by
  have pos : 0 < (g.period : ℤ) := by exact_mod_cast g.positive
  apply and_congr Iff.rfl
  constructor
  · intro h
    let k := number g y.onset
    have lo : x.onset - g.phase < k*g.period := (Int.ediv_lt_iff_lt_mul pos).mp h
    have hi : k*g.period ≤ y.onset - g.phase := Int.ediv_mul_le _ pos.ne'
    exact ⟨g.phase+k*g.period, ⟨k, by ring⟩, by omega, by omega⟩
  rintro ⟨t,⟨k,hk⟩,lo,hi⟩
  rw [mul_comm] at hk
  exact lt_of_lt_of_le ((Int.ediv_lt_iff_lt_mul pos).mpr
    (show x.onset - g.phase < k*g.period by omega))
    ((Int.le_ediv_iff_mul_le pos).mpr (show k*g.period ≤ y.onset - g.phase by omega))

def enlarge (k : ℕ) (hk : 0 < k) (g : Grid) : Grid :=
  ⟨k*g.period,k*g.phase,Nat.mul_pos hk g.positive⟩

def expand (k : ℕ) (x : Syllable) := {x with onset := k*x.onset}

theorem phase_scale (k : ℕ) (hk : 0 < k) (g : Grid) (t : ℤ) :
    phase (enlarge k hk g) (k*t) = k * phase g t := by
  simp only [phase, enlarge, Nat.cast_mul, ← mul_sub]
  exact Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hk)

theorem number_scale (k : ℕ) (hk : 0 < k) (g : Grid) (t : ℤ) :
    number (enlarge k hk g) (k*t) = number g t := by
  simp only [number, enlarge, Nat.cast_mul, ← mul_sub]
  exact Int.mul_ediv_mul_of_pos _ _ (by exact_mod_cast hk)

theorem selected (k : ℕ) (xs : List Syllable) (id : ℕ) :
    rhymes id (xs.map (expand k)) = (rhymes id xs).map (expand k) ∧
    stresses (xs.map (expand k)) = (stresses xs).map (expand k) := by
  simp only [rhymes, stresses, List.filter_map, Function.comp_def, expand, and_self]

theorem positions_scale (k : ℕ) (hk : 0 < k) (g : Grid) (xs : List Syllable) :
    positions (enlarge k hk g) (xs.map (expand k)) =
    (positions g xs).map (fun t : ℤ ↦ (k : ℤ) * t) := by
  simp only [positions, List.map_map, Function.comp_def, expand, phase_scale]

theorem count_scale (k : ℕ) (hk : 0 < k) (g : Grid) (i : ℤ) (xs : List Syllable) :
    count (enlarge k hk g) i (xs.map (expand k)) = count g i xs := by
  simp only [count, List.filter_map, Function.comp_def, expand, number_scale, List.length_map]

theorem cross_scale (k : ℕ) (hk : 0 < k) (g : Grid) (x y : Syllable) :
    Cross (enlarge k hk g) (expand k x) (expand k y) ↔ Cross g x y := by
  simp only [Cross, expand, number_scale]

theorem carries_scale (k : ℕ) (hk : 0 < k) (g : Grid) : ∀ xs : List Syllable,
    carries (enlarge k hk g) (xs.map (expand k)) = carries g xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs => by
    have ih := carries_scale k hk g (y :: xs)
    simp only [List.map_cons] at ih ⊢
    simp only [carries, ih, cross_scale]
    rfl

theorem accompaniment (k : ℕ) (hk : 0 < k) (x : Syllable) (hits : List ℤ) :
    (expand k x).onset ∈ hits.map (fun t : ℤ ↦ (k : ℤ) * t) ↔ x.onset ∈ hits := by
  constructor
  · intro h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    change (k : ℤ)*t = (k : ℤ)*x.onset at eq
    have pos : 0 < (k : ℤ) := by exact_mod_cast hk
    exact (mul_left_cancel₀ pos.ne' eq) ▸ ht
  exact fun h ↦ List.mem_map.mpr ⟨_, h, rfl⟩

namespace Example
private def line : List Syllable :=
  [⟨"明",3,0,some 1,true⟩,⟨"月",4,0,none,false⟩,⟨"星",5,1,some 1,false⟩]
private def three : Grid := ⟨3,0,by decide⟩
private def four : Grid := ⟨4,0,by decide⟩
private def beat : Grid := ⟨2,0,by decide⟩

theorem rebar :
    positions four (rhymes 1 line) = [3,1] ∧ positions three (rhymes 1 line) = [0,2] ∧
    positions beat (stresses line) = [1] ∧ carries four line = [0] ∧ carries three line = [] ∧
    count beat 2 line = 2 ∧ count four 1 line = 2 ∧ count three 1 line = 3 ∧
    positions (enlarge 2 (by decide) beat) line ≠ (positions beat line).map (2 * ·) := by
  decide +kernel

end Example
end Musiclib.Syntax.Styles.Flow
