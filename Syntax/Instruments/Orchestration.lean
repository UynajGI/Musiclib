import Syntax.Instruments.Ensemble
import Syntax.Alignment
import Math.Sound.Scene

namespace Musiclib.Syntax.Instruments
open Musiclib.Core Musiclib.Sound Musiclib.Acoustics

inductive Desk where
  | flute | piccolo | clarinet | horn | trumpet | violin | viola | cello | bass
  deriving DecidableEq

inductive Technique where
  | ordinary | flutter | mute | pizzicato | sulPonticello | harmonic
  deriving DecidableEq

def Desk.player : Desk → Instrument
  | .flute => ⟨⟨0,0⟩,⟨60,93⟩⟩
  | .piccolo => ⟨⟨7,12⟩,⟨74,103⟩⟩
  | .clarinet => EnsembleExample.clarinet
  | .horn => ⟨⟨-4,-7⟩,⟨41,72⟩⟩
  | .trumpet => ⟨⟨-1,-2⟩,⟨52,82⟩⟩
  | .violin => ⟨⟨0,0⟩,⟨55,96⟩⟩
  | .viola => ⟨⟨0,0⟩,⟨48,84⟩⟩
  | .cello => ⟨⟨0,0⟩,⟨36,76⟩⟩
  | .bass => ⟨⟨-7,-12⟩,⟨28,60⟩⟩

def Desk.strings (d : Desk) : Bool := [Desk.violin,.viola,.cello,.bass].contains d

def Desk.canPlay (d : Desk) (n : Note) : Technique → Bool
  | .ordinary => true
  | .flutter => [Desk.flute,.piccolo,.trumpet].contains d && decide (n.start + 1 ≤ n.stop)
  | .mute => d.strings || d == .horn || d == .trumpet
  | .pizzicato => d.strings && decide (n.stop ≤ n.start + 2)
  | .sulPonticello => d.strings
  | .harmonic => d.strings && decide (d.player.compass.low + 12 ≤ n.pitch.chromatic)

structure Chair where
  desk : Desk
  music : Voice
  articulation : Technique
  gain : ℕ
  bands : ℤ → ℕ → ℕ

def Chair.part (x : Chair) : Part := ⟨x.desk.player,x.music,x.bands,x.gain⟩

def Chair.valid (x : Chair) : Bool :=
  let ns := line 0 (x.desk.player.concertVoice x.music)
  decide (x.desk.player.inRange x.music) && !ns.isEmpty &&
    ns.all (fun n ↦ x.desk.canPlay n x.articulation)

def doubles (a b : Chair) (shift : Interval) : Bool :=
  let u := a.desk.player.concertVoice a.music
  let v := b.desk.player.concertVoice b.music
  let moved : Instrument := ⟨shift,a.desk.player.compass⟩
  a.valid && b.valid && decide (moved.concertVoice u = v)

def blend (xs : List Chair) (t : Duration) (low high : ℕ) : Option ℚ :=
  let ps := xs.map Chair.part
  let a := mix ps t low
  let b := mix ps t high
  if a + b = 0 then none else some ((b : ℚ) / (a + b : ℕ))

def tutti (s : Score) (xs : List Chair) : Bool :=
  decide (2 ≤ xs.length) && xs.all Chair.valid &&
    decide (concertScore (xs.map Chair.part) = s) &&
    xs.zipIdx.all (fun x ↦ (notes s).any fun n ↦ (line x.2 x.1.music).any fun m ↦
      decide (m.overlaps n ∧ m.voice ≠ n.voice))

structure Calibration (lead : Part) (back : List Part) (t : Duration) (band : ℕ)
    (m : MaskingModel) (s : Spectrum) (p : Partial) (w : ℝ) : Prop where
  above : m.quietPower < p.2.val ^ 2
  leadScale : (p.2.val ^ 2 - m.quietPower) / m.ratio = (lead.level t band : ℝ)
  backScale : bandPower s p.1 w = (mix back t band : ℝ)

theorem masking_boundary {lead : Part} {back : List Part} {a n : Note} {band : ℕ}
    {m : MaskingModel} {s : Spectrum} {p : Partial} {w : ℝ}
    (ha : a ∈ notes (writtenScore (lead :: back))) (hn : n ∈ line 0 lead.written)
    (ht : n.active a.start) (h : Balanced lead back band 0)
    (c : Calibration lead back a.start band m s p w) :
    m.Masked s p w ↔ lead.level a.start band = mix back a.start band := by
  have bound : mix back a.start band ≤ lead.level a.start band := h a ha n hn ht
  rw [m.masked_iff s p w c.above,c.leadScale,c.backScale,Nat.cast_le]
  exact ⟨fun he ↦ le_antisymm he bound,fun he ↦ he.le⟩

theorem strict_clear {lead : Part} {back : List Part} {a n : Note} {band : ℕ}
    {m : MaskingModel} {s : Spectrum} {p : Partial} {w : ℝ}
    (ha : a ∈ notes (writtenScore (lead :: back))) (hn : n ∈ line 0 lead.written)
    (ht : n.active a.start) (h : Balanced lead back band 1)
    (c : Calibration lead back a.start band m s p w) : ¬ m.Masked s p w := by
  have eq := masking_boundary ha hn ht (balance_weaken h (Nat.zero_le 1)) c
  have := h a ha n hn ht
  rw [eq]
  omega

namespace Orchestra

def flute : Chair := ⟨.flute,⟨[.note ⟨.D,0,4⟩ 2]⟩,.flutter,1,fun _ b ↦ if b = 0 then 1 else 3⟩
def piccolo : Chair := { flute with desk := .piccolo }
def cello : Chair := ⟨.cello,⟨[.note ⟨.D,0,3⟩ 2]⟩,.pizzicato,1,fun _ _ ↦ 2⟩

theorem doubling : doubles flute piccolo ⟨7,12⟩ = true ∧ doubles flute piccolo ⟨0,0⟩ = false ∧
    Chair.valid { flute with articulation := .pizzicato } = false ∧
    tutti (concertScore [flute.part,cello.part]) [flute,cello] = true ∧
    blend [flute,cello] 1 0 1 = some (5 / 8) ∧ blend [flute,cello] 2 0 1 = none := by
  decide +kernel

end Orchestra

private theorem event_of_note {v : Voice} {a : Note} (ha : a ∈ line 0 v) :
    ∃ e ∈ timeline v, a.start = e.start ∧ a.stop = e.stop ∧
      ∀ i, ∃ b ∈ line i v, b.start = e.start := by
  unfold line at ha
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp ha
  cases hp : e.pitch with
  | none => simp [hp] at h
  | some pitch =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst a
    refine ⟨e, he, rfl, rfl, fun i ↦ ⟨⟨i, e.index, pitch, e.start, e.stop⟩, ?_, rfl⟩⟩
    exact List.mem_filterMap.mpr ⟨e, he, by simp [hp]⟩

private theorem active_unique {v : Voice} {a b : Note} {t : Duration}
    (ha : a ∈ line 0 v) (hb : b ∈ line 0 v) (at' : a.active t) (bt : b.active t) :
    a.start = b.start ∧ a.stop = b.stop := by
  obtain ⟨x, hx, ax, ax', _⟩ := event_of_note ha
  obtain ⟨y, hy, by', by'', _⟩ := event_of_note hb
  have compare {xs : List TimedEvent} (ho : Alignment.Ordered xs) (h : x ∈ xs) (k : y ∈ xs) :
      x = y ∨ x.stop ≤ y.start ∨ y.stop ≤ x.start := by
    induction xs with
    | nil => cases h
    | cons z zs ih =>
      obtain ⟨hz, hs⟩ := List.pairwise_cons.mp ho
      rcases List.mem_cons.mp h with rfl | h <;> rcases List.mem_cons.mp k with he | k
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl (hz y k).1)
      · exact Or.inr (Or.inr (by rw [he]; exact (hz x h).1))
      · exact ih hs h k
  rcases compare (Alignment.ordered v) hx hy with eq | h | h
  · rw [ax, ax', by', by'', eq]
    exact ⟨rfl, rfl⟩
  · rw [← ax', ← by'] at h
    exact ((overlap_of_active at' bt).2.not_ge h).elim
  · rw [← by'', ← ax] at h
    exact ((overlap_of_active at' bt).1.not_ge h).elim

private theorem start_mem {ps : List Part} {p : Part} (hp : p ∈ ps) {a : Note}
    (ha : a ∈ line 0 p.written) : ∃ b ∈ notes (writtenScore ps), b.start = a.start := by
  let vs := (writtenScore ps).voices
  have fst : vs.zipIdx.map Prod.fst = vs := by apply List.ext_getElem <;> simp
  have hv : p.written ∈ vs.zipIdx.map Prod.fst := by
    rw [fst]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨⟨v,i⟩, hvi, he⟩ := List.mem_map.mp hv
  change v = p.written at he
  subst v
  obtain ⟨e, _, hs, _, h⟩ := event_of_note ha
  obtain ⟨b, hb, hb'⟩ := h i
  exact ⟨b, List.mem_flatMap.mpr ⟨(p.written, i), hvi, hb⟩, hb'.trans hs.symm⟩

private theorem sum_mono {α : Type} (xs : List α) (f g : α → ℕ) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private theorem level_mono (p : Part) (band : ℕ) {s t : Duration}
    (h : ∀ a ∈ line 0 p.written, a.active s → a.active t) : p.level s band ≤ p.level t band := by
  unfold Part.level
  apply sum_mono
  intro a ha
  by_cases hs : a.active s
  · rw [ite_eq_left hs, ite_eq_left (h a ha hs)]
  · rw [ite_eq_right hs]
    exact Nat.zero_le _

theorem latest_onset {lead : Part} (back : List Part) (band : ℕ) {n : Note} {t : Duration}
    (hn : n ∈ line 0 lead.written) (ht : n.active t) :
    ∃ a ∈ notes (writtenScore (lead :: back)), n.active a.start ∧ a.start ≤ t ∧
      mix back t band ≤ mix back a.start band ∧ lead.level a.start band ≤ lead.level t band := by
  let starts := (notes (writtenScore (lead :: back))).toFinset.filter fun b ↦ b.start ≤ t
  obtain ⟨b, hb, eq⟩ := start_mem (ps := lead :: back) (by simp) hn
  have mem : b ∈ starts := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, eq.le.trans ht.1⟩
  obtain ⟨a, ha, last⟩ := starts.exists_max_image Note.start ⟨b, mem⟩
  obtain ⟨ha', le⟩ := Finset.mem_filter.mp ha
  have active : n.active a.start := ⟨eq.ge.trans (last b mem), le.trans_lt ht.2⟩
  refine ⟨a, List.mem_toFinset.mp ha', active, le, ?_, ?_⟩
  · unfold mix
    apply sum_mono
    intro p hp
    apply level_mono
    intro m hm hmt
    obtain ⟨c, hc, ec⟩ := start_mem (List.mem_cons_of_mem lead hp) hm
    have mc : c ∈ starts := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, ec.le.trans hmt.1⟩
    exact ⟨ec.ge.trans (last c mc), le.trans_lt hmt.2⟩
  · apply level_mono
    intro m hm hma
    obtain ⟨hs, he⟩ := active_unique hm hn hma active
    exact ⟨hs.le.trans ht.1, ht.2.trans_le he.ge⟩

theorem balanced_iff (lead : Part) (back : List Part) (band margin : ℕ) :
    Balanced lead back band margin ↔
    ∀ n ∈ line 0 lead.written, ∀ t, n.active t → mix back t band + margin ≤ lead.level t band := by
  constructor
  · intro h n hn t ht
    obtain ⟨a, ha, act, _, bg, fg⟩ := latest_onset back band hn ht
    exact (Nat.add_le_add_right bg margin).trans ((h a ha n hn act).trans fg)
  · exact fun h a _ n hn ht ↦ h n hn a.start ht

theorem clear_throughout {lead : Part} {back : List Part} {n : Note} {band : ℕ}
    {m : MaskingModel} {s : Duration → Spectrum} {p : Duration → Partial} {w : Duration → ℝ}
    (hn : n ∈ line 0 lead.written) (h : Balanced lead back band 1)
    (c : ∀ t, n.active t → Calibration lead back t band m (s t) (p t) (w t)) :
    ∀ t, n.active t → ¬ m.Masked (s t) (p t) (w t) := by
  intro t ht
  have bound := (balanced_iff _ _ _ _).mp h n hn t ht
  have cal := c t ht
  rw [m.masked_iff _ _ _ cal.above, cal.leadScale, cal.backScale, Nat.cast_le]
  omega

theorem crescendo_missed :
    let back := fun t : ℝ ↦ 2*t
    back 0 < 1 ∧ (3/4 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧ 1 < back (3/4) := by norm_num

end Musiclib.Syntax.Instruments
