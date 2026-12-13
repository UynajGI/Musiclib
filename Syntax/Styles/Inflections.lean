import Syntax.Styles.Arrangements
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Musiclib.Syntax.Styles.Blues
open Musiclib.Core Musiclib.Syntax.Jazz Musiclib.Syntax.Fugue

def Band (a b t x : ℝ) := ∃ n : ℤ, a ≤ x-t-12000*n ∧ x-t-12000*n ≤ b

theorem translated (a b t x d : ℝ) : Band a b (t+d) (x+d) ↔ Band a b t x := by
  unfold Band
  rw [add_sub_add_right_eq_sub]

theorem octaves (a b t x : ℝ) (k : ℤ) : Band a b t (x+12000*k) ↔ Band a b t x := by
  constructor
  · rintro ⟨n,l,h⟩
    refine ⟨n-k, ?_, ?_⟩ <;> push_cast <;> linarith
  rintro ⟨n,l,h⟩
  refine ⟨n+k, ?_, ?_⟩ <;> push_cast <;> linarith

theorem grid_iff (a b t x : ℤ) (ha : 0 ≤ a) (hb : b < 12000) :
    Band a b t x ↔ a ≤ (x-t) % 12000 ∧ (x-t) % 12000 ≤ b := by
  constructor
  · rintro ⟨n,l,h⟩
    have lo : a ≤ x-t-12000*n := by exact_mod_cast l
    have hi : x-t-12000*n ≤ b := by exact_mod_cast h
    have eq : (x-t) % 12000 = x-t-12000*n := by omega
    exact eq.symm ▸ And.intro lo hi
  rintro ⟨l,h⟩
  refine ⟨(x-t)/12000, ?_, ?_⟩
  · exact_mod_cast (show a ≤ x-t-12000*((x-t)/12000) by omega)
  exact_mod_cast (show x-t-12000*((x-t)/12000) ≤ b by omega)

def measured (t x : ℝ) :=
  Band 2568 3591 t x ∨ Band 5626 6063 t x ∨ Band 10067 10717 t x

theorem measured_grid (t x : ℤ) :
    let z := (x-t) % 12000
    measured t x ↔ (2568 ≤ z ∧ z ≤ 3591) ∨ (5626 ≤ z ∧ z ≤ 6063) ∨
      (10067 ≤ z ∧ z ≤ 10717) := by
  simpa [measured] using
    or_congr (grid_iff 2568 3591 t x (by decide) (by decide))
      (or_congr (grid_iff 5626 6063 t x (by decide) (by decide))
        (grid_iff 10067 10717 t x (by decide) (by decide)))

theorem symmetric_iff (r : ℕ) (c t x : ℤ) (lo : (r : ℤ) ≤ c) (hi : c + r < 12000) :
    Band (↑(c-r : ℤ)) (↑(c+r : ℤ)) t x ↔ ((x-t) % 12000 - c).natAbs ≤ r := by
  rw [grid_iff (c-r) (c+r) t x (by omega) hi]
  omega

theorem inflection_iff (r : ℕ) (hr : r ≤ 1620) (t x : ℤ) :
    BlueInflection r t x ↔ Band (↑(3191-r : ℤ)) (↑(3191+r : ℤ)) t x ∨
    Band (↑(5828-r : ℤ)) (↑(5828+r : ℤ)) t x ∨ Band (↑(10379-r : ℤ)) (↑(10379+r : ℤ)) t x := by
  simp only [BlueInflection, NearCluster, symmetric_iff r 3191 t x (by omega) (by omega),
    symmetric_iff r 5828 t x (by omega) (by omega),
    symmetric_iff r 10379 t x (by omega) (by omega)]

theorem asymmetric : ¬∃ r, ∀ x : ℤ, measured 0 x ↔ BlueInflection r 0 x := by
  rintro ⟨r,h⟩
  have both (x : ℤ) := (measured_grid 0 x).symm.trans
    (show measured (↑(0 : ℤ)) x ↔ BlueInflection r 0 x by simpa using h x)
  have yes := (both 2568).mp (by decide)
  have no : ¬BlueInflection r 0 3800 := by
    rw [← both]
    decide
  unfold BlueInflection NearCluster at yes no
  omega

theorem answer_iff (w : Duration) (e : Exchange) :
    (∃ t, Response w {e with entry := t}) ↔ e.caller ≠ e.responder ∧ Sounding e.call ∧
    Sounding e.reply ∧ Voice.elapsed ((realize e.call).events ++ (realize e.reply).events) ≤ w := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨h.1,h.2.1,h.2.2.1,response_fits (e := {e with entry := t}) h⟩
  rintro ⟨ne,hc,hr,bound⟩
  rw [Voice.elapsed_append] at bound
  exact ⟨Voice.elapsed (realize e.call).events,ne,hc,hr,le_rfl,bound⟩

def bass (shape : List PC) (c : Chord) : List PC := shape.map (c.root + ·)

def Ostinato (bars : List Chord) (shape : List PC) (notes : List (List PC)) :=
  shape ≠ [] ∧ notes = bars.map (bass shape)

theorem recover_shape (shape : List PC) (c : Chord) :
    (bass shape c).map (· - c.root) = shape := by
  simp [bass, List.map_map, Function.comp_def]

theorem bass_unique {home : PC} {v : Changes} {bars : List Chord} {s t : List PC}
    {ns : List (List PC)} (h : Twelve home v bars) (hs : Ostinato bars s ns)
    (ht : Ostinato bars t ns) : s = t ∧ ns.length = 12 := by
  have eq := hs.2.symm.trans ht.2
  rw [h] at eq
  have head := (List.cons.inj eq).1
  refine ⟨?_, by rw [hs.2, List.length_map, (phrase_heads h).1]⟩
  exact (recover_shape s ⟨home,.dominant7⟩).symm.trans
    ((congrArg (List.map (· - home)) head).trans (recover_shape t ⟨home,.dominant7⟩))

theorem fixed_bass :
    let i : Chord := ⟨0,.dominant7⟩
    let iv : Chord := ⟨5,.dominant7⟩
    bass [0,4,7,9] i = [0,4,7,9] ∧ bass [0,4,7,9] iv = [5,9,0,2] ∧
    bass [0,4,7,9] i ≠ bass [0,4,7,9] iv := by decide +kernel

end Musiclib.Syntax.Styles.Blues
