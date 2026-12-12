import Syntax.Styles.Pattern

namespace Musiclib.Syntax.Styles.Electronic

abbrev Step := Fin 16

structure Drums where
  kick : List Step
  snare : List Step
  hat : List Step
  deriving DecidableEq

abbrev Backbeat (d : Drums) := d.snare = [4, 12]

abbrev Floor (hat : List Step) (d : Drums) :=
  d.kick = [0, 4, 8, 12] ∧ Backbeat d ∧ d.hat = hat

abbrev Breakdown (d : Drums) :=
  d.kick = [] ∧ (d.snare ≠ [] ∨ d.hat ≠ []) ∧
    d.hat.Pairwise (· < ·) ∧ d.snare.Pairwise (· < ·)

structure Sweep where
  startHz : ℕ
  samples : List ℕ
  endHz : ℕ

def frequencies (f : Sweep) := f.startHz :: (f.samples ++ [f.endHz])

abbrev Opening (bars minRise : ℕ) (f : Sweep) :=
  0 < f.startHz ∧ 0 < minRise ∧ f.startHz + minRise ≤ f.endHz ∧
  (frequencies f).length = 4 * bars + 1 ∧ (frequencies f).Pairwise (· ≤ ·)

theorem sweep_bound {bars rise : ℕ} {f : Sweep} (h : Opening bars rise f) :
    ∀ hz ∈ f.samples, f.startHz ≤ hz ∧ hz ≤ f.endHz := by
  have ordered := h.2.2.2.2
  unfold frequencies at ordered
  rw [List.pairwise_cons, List.pairwise_append] at ordered
  intro hz hh
  exact ⟨ordered.1 hz (List.mem_append_left _ hh),
    ordered.2.2.2 hz hh f.endHz (List.mem_singleton_self _)⟩

structure Passage where
  breakBar : Drums
  dropBar : Drums
  before : List Drums
  after : List Drums
  cutoff : Sweep

abbrev BreakDrop (hats : List Step) (buildBars dropBars rise : ℕ) (p : Passage) :=
  Breakdown p.breakBar ∧ Floor hats p.dropBar ∧ hats.Pairwise (· < ·) ∧
  Repeats buildBars [p.breakBar] p.before ∧ Repeats dropBars [p.dropBar] p.after ∧
  Opening buildBars rise p.cutoff

theorem kick_returns {hats : List Step} {buildBars dropBars rise : ℕ} {p : Passage}
    (h : BreakDrop hats buildBars dropBars rise p) :
    p.before.head?.map Drums.kick = some [] ∧
      p.after.head?.map Drums.kick = some [0, 4, 8, 12] := by
  rw [repeated_head h.2.2.2.1, repeated_head h.2.2.2.2.1]
  exact ⟨congrArg some h.1.1, congrArg some h.2.1.1⟩

private def hats : List Step := [2, 6, 10, 14]
private def thin : Drums := ⟨[], [4, 12], hats⟩
private def full : Drums := ⟨[0, 4, 8, 12], [4, 12], hats⟩
private def opening : Sweep := ⟨200, [300, 450, 700, 1200, 1800, 2600, 4000], 6000⟩
private def build : Passage := ⟨thin, full, [thin, thin], [full, full], opening⟩

theorem release : BreakDrop hats 2 2 5000 build ∧ ¬ BreakDrop hats 2 2 6000 build ∧
    ¬ BreakDrop hats 2 2 5000 { build with after := [thin, full] } ∧
    ¬ Floor hats { full with snare := [0, 8] } ∧
    ¬ Opening 2 5000 { opening with samples := [300, 450, 400, 1200, 1800, 2600, 4000] } := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Styles.Electronic
