import Math.Geometry.Geodesics
import Math.SetTheory.Basic
import Syntax.Counterpoint.SpeciesEvidence
import Syntax.Bridges.Recovery
import Syntax.Bridges.Readings

namespace Musiclib.Syntax.Bridges.Motion
open Musiclib.Core Musiclib.Syntax.Counterpoint Musiclib.Math.Geometry.VoiceLeading
open Musiclib.Math.SetTheory (T T_smul)
open scoped ENNReal
noncomputable section

def low : SpelledPitch := ⟨.C, 0, 4⟩
def high : SpelledPitch := ⟨.G, 0, 4⟩
def nextLow : SpelledPitch := ⟨.D, -1, 4⟩
def nextHigh : SpelledPitch := ⟨.A, -1, 4⟩

def lowerVoice : Voice :=
  ⟨[.note low 1, .note nextLow 1, .note low 1]⟩

def upperVoice : Voice :=
  ⟨[.note high 1, .note nextHigh 1, .note ⟨.C, 0, 5⟩ 1]⟩

def phrase := CounterpointInput.ofVoices lowerVoice upperVoice

def start := pitchClasses ∞ ![(0 : ℝ), -5]
def finish := pitchClasses ∞ ![(1 : ℝ), -4]

theorem lower_bound {n : ℕ} [NeZero n] (x y : Voicing n ∞) (i : Fin n) (d : ℝ)
    (h : ∀ j, d ≤ dist (x i) (y j)) : d ≤ minDist x y :=
  (h (matching x y i)).trans (PiLp.dist_apply_le x (reorder (matching x y) y) i)

theorem shortest : minDist start finish = dist start (reorder (Equiv.refl _) finish) := by
  have short (u v : ℝ) (h : |u-v| ≤ 6) : dist (u : AddCircle (12 : ℝ)) v = |u-v| := by
    rw [dist_eq_norm_sub, ← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff 12 (by norm_num)).mpr (by norm_num; exact h)
  have lo : 1 ≤ minDist start finish := by
    apply lower_bound start finish 0
    intro j
    fin_cases j
    · change (1 : ℝ) ≤ dist ((0 : ℝ) : AddCircle (12 : ℝ)) (1 : ℝ)
      rw [short 0 1 (by norm_num)]
      norm_num
    · change (1 : ℝ) ≤ dist ((0 : ℝ) : AddCircle (12 : ℝ)) (-4 : ℝ)
      rw [short 0 (-4) (by norm_num)]
      norm_num
  apply (max_match_iff _ _ _).mpr
  intro i
  refine le_trans ?_ lo
  fin_cases i
  · change dist ((0 : ℝ) : AddCircle (12 : ℝ)) (1 : ℝ) ≤ 1
    rw [short 0 1 (by norm_num)]
    norm_num
  · change dist ((-5 : ℝ) : AddCircle (12 : ℝ)) (-4 : ℝ) ≤ 1
    rw [short (-5) (-4) (by norm_num)]
    norm_num

theorem parallel : minDist start finish = dist start (reorder (Equiv.refl _) finish) ∧
    low.pitchClass = 0 ∧ high.pitchClass = -5 ∧ nextLow.pitchClass = 1 ∧
    nextHigh.pitchClass = -4 ∧ Interval.between low nextLow = Interval.between high nextHigh ∧
    Species.parallels phrase ≠ [] := by
  exact ⟨shortest, by decide +kernel⟩

theorem parallel_forbidden (k : Species) :
    minDist start finish = dist start (reorder (Equiv.refl _) finish) ∧
    ¬ ValidCounterpoint (speciesRules k) lowerVoice upperVoice := by
  obtain ⟨best, _, _, _, _, _, bad⟩ := parallel
  refine ⟨best, fun h ↦ bad ((Species.parallels_iff phrase).mpr ?_)⟩
  exact ((Species.valid_iff k _ _).mp h).2.2.2.2.1

theorem restricted {X : Type} (cost : X → ℝ) (legal : X → Prop) (x : X)
    (best : ∀ y, cost x ≤ cost y) :
    (∃ y, legal y ∧ cost y = cost x) ↔
      ∃ y, legal y ∧ (∀ z, legal z → cost y ≤ cost z) ∧ cost y ≤ cost x := by
  constructor
  · rintro ⟨y, h, e⟩
    exact ⟨y, h, fun z _ ↦ e.le.trans (best z), e.le⟩
  · rintro ⟨y, h, _, le⟩
    exact ⟨y, h, le_antisymm le (best y)⟩

open Harmony.Examples in
theorem inner : outer authentic = outer wrongSeventh ∧
    cadenceTask.accepts authentic ≠ cadenceTask.accepts wrongSeventh := by
  refine ⟨inner_parts_matter.1, ?_⟩
  rw [inner_parts_matter.2.2.1, inner_parts_matter.2.2.2]
  decide

open Harmony.Examples in
theorem inner_resolution :
    outer authentic = outer wrongSeventh ∧
    authentic.voices[1]? = some (pair ⟨.F, 0, 4⟩ ⟨.E, 0, 4⟩) ∧
    wrongSeventh.voices[1]? = some (pair ⟨.F, 0, 4⟩ ⟨.G, 0, 4⟩) ∧
    cadenceTask.accepts authentic = true ∧ cadenceTask.accepts wrongSeventh = false :=
  ⟨inner_parts_matter.1, rfl, rfl, inner_parts_matter.2.2⟩

theorem centers : Readings.tree 1 ≠ Readings.tree 2 ∧
    (Readings.tree 1).surface = (Readings.tree 2).surface :=
  ⟨Readings.distinct.1, Readings.distinct.2.1⟩

abbrev Four := Fin 4 → SpelledPitch
abbrev Assignment := Equiv.Perm (Fin 4)

def points (x : Four) : Voicing 4 ∞ :=
  pitchClasses ∞ (fun i ↦ ((x i).chromatic : ℝ))

def line (x y : Four) (σ : Assignment) (i : Fin 4) : Voice :=
  ⟨[.note (x i) 1, .note (y (σ i)) 1]⟩

def chords (x y : Four) (σ : Assignment) : List Functional.Triad :=
  [⟨x 0, x 1, x 2⟩, ⟨y (σ 0), y (σ 1), y (σ 2)⟩]

variable (x y : Four) (δ : Fin 4 → PitchClass12) (k : Species) (key : SpelledPitch)

def Liftable (σ : Assignment) : Prop :=
  ∃ d : Fin 4 → Interval, ∀ i,
    (d i).applyTo (x i) = y (σ i) ∧ ((d i).chromatic : PitchClass12) = δ i

theorem liftable_iff (σ : Assignment) :
    Liftable x y δ σ ↔ ∀ i, (y (σ i)).pitchClass = (x i).pitchClass + δ i := by
  constructor
  · rintro ⟨d, hd⟩ i
    rw [← (hd i).1, Interval.pitchClass_applyTo, (hd i).2]
  · intro h
    refine ⟨fun i ↦ Interval.between (x i) (y (σ i)), fun i ↦ ⟨Interval.applyTo_between _ _, ?_⟩⟩
    apply add_left_cancel (a := (x i).pitchClass)
    rw [← Interval.pitchClass_applyTo, Interval.applyTo_between, h i]

theorem action_iff (σ : Assignment) :
    Liftable x y δ σ ↔ ∀ i, (y (σ i)).pitchClass = T (δ i) • (x i).pitchClass := by
  simp only [liftable_iff, T_smul]

def cost (σ : Assignment) := dist (points x) (reorder σ (points y))

def Traces (σ : Assignment) : Prop :=
  ∃ γ : Set.Icc (0 : ℝ) 1 → Chord 4 ∞,
    γ ⟨0, by norm_num⟩ = chord (points x) ∧ γ ⟨1, by norm_num⟩ = chord (points y) ∧
    ∀ s t, chordDist (.inl rfl) (γ s) (γ t) = |s.val - t.val| * cost x y σ

theorem geodesic_iff (σ : Assignment) :
    Traces x y σ ↔ minDist (points x) (points y) = cost x y σ := by
  constructor
  · rintro ⟨γ, a, b, speed⟩
    have h := speed ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
    rw [a, b] at h
    change minDist (points x) (points y) = |(0 : ℝ) - 1| * cost x y σ at h
    simpa only [zero_sub, abs_neg, abs_one, one_mul] using h
  · intro h
    obtain ⟨γ, a, b, speed⟩ := max_geodesic (chord (points x)) (chord (points y))
    refine ⟨γ, a, b, fun s t ↦ ?_⟩
    rw [← h]
    exact speed s t

def Compatible (σ : Assignment) : Prop :=
  Liftable x y δ σ ∧ minDist (points x) (points y) = dist (points x) (reorder σ (points y)) ∧
  ValidCounterpoint (speciesRules k) (line x y σ 0) (line x y σ 3) ∧
  ∃ t, t ∈ Functional.analyses key .tonic (chords x y σ)

def Conditions (σ : Assignment) : Prop :=
  (∀ i, (y (σ i)).pitchClass = T (δ i) • (x i).pitchClass) ∧
  (∀ i, dist (points x i) (points y (σ i)) ≤ minDist (points x) (points y)) ∧
  Species.Conforms k (CounterpointInput.ofVoices (line x y σ 0) (line x y σ 3)) ∧
  Functional.Blocks key (chords x y σ) ∧ Functional.HasTonic key (chords x y σ)

theorem compatible_iff (σ : Assignment) :
    Compatible x y δ k key σ ↔ Conditions x y δ k key σ := by
  unfold Compatible Conditions
  rw [action_iff, max_match_iff, Species.valid_iff, Functional.parses_iff]

theorem exists_compatible :
    (∃ σ, Compatible x y δ k key σ) ↔ ∃ σ, Conditions x y δ k key σ :=
  exists_congr (compatible_iff x y δ k key)

def Permitted (σ : Assignment) : Prop :=
  Liftable x y δ σ ∧ ValidCounterpoint (speciesRules k) (line x y σ 0) (line x y σ 3) ∧
  ∃ t, t ∈ Functional.analyses key .tonic (chords x y σ)

theorem permitted_path_iff (σ : Assignment) :
    Permitted x y δ k key σ ∧ Traces x y σ ↔ Conditions x y δ k key σ := by
  rw [geodesic_iff, ← compatible_iff]
  exact ⟨fun h ↦ ⟨h.1.1, h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

theorem restricted_iff : (∃ σ, Conditions x y δ k key σ) ↔
    ∃ σ, Permitted x y δ k key σ ∧
      (∀ τ, Permitted x y δ k key τ → cost x y σ ≤ cost x y τ) ∧
      cost x y σ ≤ minDist (points x) (points y) := by
  let best := matching (points x) (points y)
  have opt : ∀ τ, cost x y best ≤ cost x y τ := minDist_le (points x) (points y)
  refine Iff.trans ?_ (restricted (cost x y) (Permitted x y δ k key) best opt)
  apply exists_congr
  intro σ
  rw [← permitted_path_iff, geodesic_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.symm⟩, fun h ↦ ⟨h.1, h.2.symm⟩⟩

def tonicFour : Four := ![low, ⟨.E, 0, 4⟩, high, ⟨.C, 0, 5⟩]

theorem tonic_repeat :
    Compatible tonicFour tonicFour (fun _ ↦ 0) .first low (Equiv.refl _) := by
  refine ⟨(liftable_iff _ _ _ _).mpr ?_, ?_, ?_, Readings.tree 1, ?_⟩
  · intro i
    exact (add_zero _).symm
  · rw [reorder_id, dist_self, minDist_zero]
  · decide +kernel
  · exact (Functional.mem_analyses _ _ _ _).mpr ⟨rfl, (Readings.pages 1).2⟩

def centerIndex {α : Type*} : MusicTree α → ℕ
  | .event _ => 0
  | .join .left l _ => centerIndex l
  | .join .right l r => l.surface.length + centerIndex r

theorem center_split {α : Type*} (t : MusicTree α) :
    ∃ l r : List α, t.surface = l ++ t.head :: r ∧ l.length = centerIndex t := by
  induction t with
  | event => exact ⟨[], [], rfl, rfl⟩
  | join side x y hx hy =>
    cases side with
    | left =>
      obtain ⟨l, r, e, h⟩ := hx
      refine ⟨l, r ++ y.surface, ?_, h⟩
      simp only [MusicTree.surface, MusicTree.head, e, List.append_assoc, List.cons_append]
    | right =>
      obtain ⟨l, r, e, h⟩ := hy
      refine ⟨x.surface ++ l, r, ?_, ?_⟩
      · simp only [MusicTree.surface, MusicTree.head, e, List.append_assoc]
      · simp only [List.length_append, h, centerIndex]

theorem tonic_centers :
    Readings.tree 1 ∈ Functional.analyses low .tonic (chords tonicFour tonicFour (Equiv.refl _)) ∧
    Readings.tree 2 ∈ Functional.analyses low .tonic (chords tonicFour tonicFour (Equiv.refl _)) ∧
    (Readings.tree 1).head = (Readings.tree 2).head ∧
    centerIndex (Readings.tree 1) = 0 ∧ centerIndex (Readings.tree 2) = 1 :=
  ⟨(Functional.mem_analyses _ _ _ _).mpr ⟨rfl, (Readings.pages 1).2⟩,
    (Functional.mem_analyses _ _ _ _).mpr ⟨rfl, (Readings.pages 2).2⟩, rfl, rfl, rfl⟩

end
end Musiclib.Syntax.Bridges.Motion
