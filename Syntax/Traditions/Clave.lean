import Syntax.Traditions.Pulse

namespace Musiclib.Syntax.Traditions.Clave

open Musiclib.Core Pulse

def son : Pattern 16 := {0, 3, 6, 10, 12}
def rumba : Pattern 16 := {0, 3, 7, 10, 12}

def swapBars (p : Pattern 16) : Pattern 16 := rotate 8 p

theorem swap_twice (p : Pattern 16) : swapBars (swapBars p) = p := by
  unfold swapBars
  rw [rotate_add, show (8 : ZMod 16) + 8 = 0 by decide]
  simp [rotate]

theorem orientations : swapBars son = {2, 4, 8, 11, 14} ∧
    swapBars rumba = {2, 4, 8, 11, 15} ∧
    son ∩ rumba = {0, 3, 10, 12} ∧ swapBars son ∩ swapBars rumba = {2, 4, 8, 11} := by
  decide +kernel

def plays (p : Pattern 16) (v : Voice) : Bool := fits (NNRat.divNat 1 2) p v

theorem distinguishing_stroke {v : Voice} (hs : plays son v = true) (hr : plays rumba v = true) :
    False := by
  have eq := ((fits_iff _ son v).mp hs).2.2.2.symm.trans ((fits_iff _ rumba v).mp hr).2.2.2
  have h : (slots son).map (fun i ↦ (i : Duration) * NNRat.divNat 1 2) ≠
      (slots rumba).map (fun i ↦ (i : Duration) * NNRat.divNat 1 2) := by decide +kernel
  exact h eq

private def hit (eighths : ℕ) : Event := .note ⟨.A, 0, 4⟩ (NNRat.divNat eighths 2)
private def straight : Voice := ⟨[hit 3, hit 3, hit 4, hit 2, hit 4]⟩
private def delayed : Voice := ⟨[hit 3, hit 4, hit 3, hit 2, hit 4]⟩
private def twoSideFirst : Voice := ⟨[.rest 1, hit 2, hit 4, hit 3, hit 3, hit 2]⟩

theorem son_examples :
    plays son straight = true ∧ plays son delayed = false ∧
    plays (swapBars son) twoSideFirst = true ∧ plays son twoSideFirst = false := by
  decide +kernel

theorem rumba_examples :
    plays rumba delayed = true ∧ plays rumba straight = false ∧
    plays (swapBars rumba) ⟨[.rest 1, hit 2, hit 4, hit 3, hit 4, hit 1]⟩ = true ∧
    plays (swapBars rumba) twoSideFirst = false := by
  decide +kernel

end Musiclib.Syntax.Traditions.Clave
