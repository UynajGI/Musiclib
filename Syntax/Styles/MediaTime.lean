import Mathlib.Data.Fintype.Card
import Syntax.Styles.Media

namespace Musiclib.Syntax.Styles.Film.MediaTime
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Syntax.Analysis.Narrative Screening

variable {T U : Type*} [LinearOrder T] [LinearOrder U]

theorem weak_order_iff (f : T → U) :
    (∀ t : ℕ → T, Monotone t → Monotone (f ∘ t)) ↔ Monotone f := by
  constructor
  · intro allTimes x y xy
    let t : ℕ → T := fun n ↦ if n = 0 then x else y
    have ht : Monotone t := by
      intro i j hij
      by_cases hi : i = 0
      · by_cases hj : j = 0 <;> simp [t, hi, hj, xy]
      · have hj : j ≠ 0 := by omega
        simp [t, hi, hj]
    exact allTimes t ht (show 0 ≤ (1 : ℕ) by decide)
  · exact fun hf _ ht ↦ hf.comp ht

theorem strict_iff {f : T → U} (hf : Monotone f) : StrictMono f ↔ Function.Injective f :=
  ⟨StrictMono.injective, hf.strictMono_of_injective⟩

theorem loss_iff {f : T → U} (hf : Monotone f) {x y : T} (xy : x < y) :
    ¬ f x < f y ↔ f x = f y :=
  ⟨fun h ↦ le_antisymm (hf xy.le) (not_lt.mp h), fun h ↦ not_lt.mpr h.ge⟩

def rate (c : Clock) := c.bpm * c.ticksPerBeat

def cell (c : Clock) (k t : ℕ) : Prop :=
  k * rate c ≤ t * 60 * c.fps + rate c / 2 ∧
    t * 60 * c.fps + rate c / 2 < (k + 1) * rate c

theorem cell_iff {c : Clock} (hr : 0 < rate c) (k t : ℕ) :
    frameAt c t = k ↔ cell c k t := by
  unfold cell
  rw [← Nat.le_div_iff_mul_le hr, ← Nat.div_lt_iff_lt_mul hr]
  change frameAt c t = k ↔ k ≤ frameAt c t ∧ frameAt c t < k + 1
  omega

theorem frame_loss_iff {c : Clock} (hr : 0 < rate c) {warp : ℕ → ℕ} (hw : Monotone warp)
    {x y : ℕ} (xy : x < y) :
    ¬ frameAt c (warp x) < frameAt c (warp y) ↔
    ∃ k, cell c k (warp x) ∧ cell c k (warp y) := by
  have mono : Monotone (fun n ↦ frameAt c (warp n)) := by
    intro i j hij
    simpa [playback] using playback_mono c 0 (hw hij)
  rw [loss_iff mono xy]
  simp only [← cell_iff hr]
  exact ⟨fun e ↦ ⟨_, rfl, e.symm⟩, fun ⟨_, h, k⟩ ↦ h.trans k.symm⟩

theorem finite_collision {c : Clock} {n m : ℕ} {t : Fin n → ℕ} (ht : StrictMono t)
    (bounded : ∀ i, frameAt c (t i) < m) (more : m < n) :
    ∃ i j, t i < t j ∧ frameAt c (t i) = frameAt c (t j) := by
  by_contra no
  let q : Fin n → Fin m := fun i ↦ ⟨_, bounded i⟩
  have inj : Function.Injective q := by
    intro i j eq
    have same : frameAt c (t i) = frameAt c (t j) := congrArg Fin.val eq
    rcases lt_trichotomy i j with h | h | h
    · exact (no ⟨i, j, ht h, same⟩).elim
    · exact h
    · exact (no ⟨j, i, ht h, same.symm⟩).elim
  exact more.not_ge (by simpa using Fintype.card_le_of_injective q inj)

theorem clip_iff (lo hi x y : ℕ) : visible lo hi [x] = visible lo hi [y] ↔
    x = y ∨ (¬ (lo ≤ x ∧ x < hi)) ∧ ¬ (lo ≤ y ∧ y < hi) := by
  by_cases eq : x = y
  · simp [eq]
  by_cases hx : lo ≤ x ∧ x < hi <;> by_cases hy : lo ≤ y ∧ y < hi <;>
    simp [visible, hx, hy, eq]

theorem collision_iff {c : Clock} (hr : 0 < rate c) (lo hi u v : ℕ) :
    visible lo hi [frameAt c u] = visible lo hi [frameAt c v] ↔
    (∃ k, cell c k u ∧ cell c k v) ∨
      (¬ (lo ≤ frameAt c u ∧ frameAt c u < hi)) ∧ ¬ (lo ≤ frameAt c v ∧ frameAt c v < hi) := by
  rw [clip_iff]
  simp only [← cell_iff hr]
  exact or_congr ⟨fun e ↦ ⟨_, rfl, e.symm⟩, fun ⟨_, h, k⟩ ↦ h.trans k.symm⟩ Iff.rfl

theorem visible_eq_iff {xs ys : List ℕ} (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·))
    (lo hi : ℕ) : visible lo hi xs = visible lo hi ys ↔
    ∀ k, lo ≤ k → k < hi → xs.count k = ys.count k := by
  let inside := fun k ↦ decide (lo ≤ k ∧ k < hi)
  have keep {k : ℕ} (hk : lo ≤ k ∧ k < hi) (zs : List ℕ) :
      (visible lo hi zs).count k = zs.count k :=
    List.count_filter (p := inside) (decide_eq_true hk)
  constructor
  · intro eq k l h
    rw [← keep ⟨l, h⟩ xs, eq, keep ⟨l, h⟩ ys]
  intro counts
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (hx.filter inside)
    (hy.filter inside) (List.perm_iff_count.mpr ?_)
  intro k
  by_cases hk : lo ≤ k ∧ k < hi
  · rw [keep hk, keep hk, counts k hk.1 hk.2]
  have gone (zs : List ℕ) : (visible lo hi zs).count k = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro present
    exact hk (of_decide_eq_true (List.mem_filter.mp present).2)
  rw [gone, gone]

def frames (c : Clock) (warp : ℕ → ℕ) (ticks : List ℕ) := ticks.map (frameAt c ∘ warp)

theorem frames_ordered (c : Clock) {warp : ℕ → ℕ} (hw : Monotone warp) {ticks : List ℕ}
    (ht : ticks.Pairwise (· ≤ ·)) : (frames c warp ticks).Pairwise (· ≤ ·) := by
  apply ht.map (frameAt c ∘ warp)
  intro i j hij
  simpa [playback] using playback_mono c 0 (hw hij)

theorem sequence_collision_iff (c d : Clock) {u v : ℕ → ℕ} (hu : Monotone u) (hv : Monotone v)
    {xs ys : List ℕ} (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) (lo hi : ℕ) :
    visible lo hi (frames c u xs) = visible lo hi (frames d v ys) ↔
    ∀ k, lo ≤ k → k < hi → (frames c u xs).count k = (frames d v ys).count k :=
  visible_eq_iff (frames_ordered c hu hx) (frames_ordered d hv hy) lo hi

theorem unordered_frames :
    (∀ k, [0, 48, 96].count k = [0, 96, 48].count k) ∧
    visible 0 97 [0, 48, 96] ≠ visible 0 97 [0, 96, 48] :=
  ⟨List.perm_iff_count.mp ((List.Perm.swap 96 48 []).cons 0), by decide⟩

theorem boundaries :
    let c : Clock := ⟨24, 120, 480⟩
    frameAt c 0 = frameAt c 19 ∧ frameAt c 19 < frameAt c 20 ∧
    visible 1 2 [frameAt c 19] = visible 1 2 [frameAt c 60] ∧
    visible 1 2 [frameAt c 19] ≠ visible 1 2 [frameAt c 20] := by decide +kernel

structure Scene where
  shot : Appearance
  story : Reading

abbrev Shown (c : Clock) (warp : ℕ → ℕ) (piece : Voice) (s : Scene) :=
  Displayed c warp piece s.shot ∧ Supported s.shot.observation (some s.story)

def Scene.pulse (s : Scene) := s.shot.observation.pulse
def Scene.phase (s : Scene) (period : ℕ) := s.pulse % period
def Scene.cue (s : Scene) : Cue := ⟨s.story.referent, s.shot.frame, s.shot.theme⟩

abbrev Recall (a b : Scene) :=
  a.pulse < b.pulse ∧ a.story.referent ≠ "" ∧ a.story.referent = b.story.referent ∧
    a.story.story = b.story.story

abbrev Reprise (a b : Scene) := ∃ v, Changed v a.shot b.shot

theorem joint_iff {a b : Scene} (later : a.pulse < b.pulse) (hf : a.shot.frame < b.shot.frame)
    (v : Variation) : Changed v a.shot b.shot ∧ Recall a b ↔
    Recurrence v a.cue b.cue ∧ a.story.story = b.story.story := by
  constructor
  · rintro ⟨h, _, name, same, time⟩
    exact ⟨⟨name, same, hf, h.2⟩, time⟩
  · rintro ⟨⟨name, same, _, h⟩, time⟩
    exact ⟨⟨later, h⟩, later, name, same, time⟩

namespace Examples
open Musiclib.Syntax.Analysis.Semiotics.Example

def clock : Clock := ⟨24, 120, 1⟩
def motif : Subject := [(⟨.C,0,4⟩,1),(⟨.E,0,4⟩,1),(⟨.G,0,4⟩,2)]
def higher : Subject := [(⟨.D,0,4⟩,1),(⟨.F,1,4⟩,1),(⟨.A,0,4⟩,2)]
def scale : Subject := [(⟨.C,0,4⟩,1),(⟨.D,0,4⟩,1),(⟨.E,0,4⟩,2)]
def music : Voice := ⟨(voice motif).events ++ (voice higher).events ++ (voice scale).events⟩
def start : Scene :=
  ⟨⟨⟨0,0,voice motif⟩,motif,0,0⟩,⟨"队伍",10,.announcement,trumpet⟩⟩
def cut : Scene :=
  ⟨⟨⟨3,4,voice higher⟩,higher,2,48⟩,⟨"使者",2,.announcement,trumpet⟩⟩
def endShot : Scene :=
  ⟨⟨⟨6,8,voice scale⟩,scale,4,96⟩,⟨"队伍",10,.procession,parade⟩⟩

def entrances := [start.pulse, cut.pulse, endShot.pulse]

theorem clipped_entrances :
    frames clock id entrances = [0, 48, 96] ∧
    frames clock (fun n ↦ n + (n - 4)) entrances = [0, 48, 144] ∧
    visible 1 96 (frames clock id entrances) =
      visible 1 96 (frames clock (fun n ↦ n + (n - 4)) entrances) ∧
    visible 1 96 (frames clock (fun n ↦ min n 4) entrances) = [48, 48] ∧
    visible 1 96 (frames clock (fun n ↦ min n 4) entrances) ≠
      visible 1 96 (frames clock id entrances) := by decide +kernel

theorem screening : Shown clock id music start ∧ Shown clock id music cut ∧
    Shown clock id music endShot ∧ start.pulse < cut.pulse ∧
    start.shot.second < cut.shot.second ∧ start.shot.frame < cut.shot.frame ∧
    cut.story.story < start.story.story ∧ start.phase 4 = cut.phase 4 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try unfold Supported) <;> decide +kernel

theorem independent : (Reprise start cut ∧ ¬ Recall start cut) ∧
    (Recall start endShot ∧ ¬ Reprise start endShot) := by
  refine ⟨⟨⟨⟨false, 2, 1⟩, by decide +kernel⟩, by decide⟩, by decide, ?_⟩
  rintro ⟨v, h⟩
  have eq := h.2.2.2.2
  have c : (⟨.C,0,4⟩ : SpelledPitch).chromatic = 60 := by decide
  have d : (⟨.D,0,4⟩ : SpelledPitch).chromatic = 62 := by decide
  have e : (⟨.E,0,4⟩ : SpelledPitch).chromatic = 64 := by decide
  cases hi : v.invert <;>
    simp [start, endShot, motif, scale, transformed, coordinates, hi, c, d, e] at eq <;> omega

end Examples
end Musiclib.Syntax.Styles.Film.MediaTime
