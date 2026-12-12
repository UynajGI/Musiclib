import Syntax.Counterpoint.Fugue

/-! # 带调性与外声部证据的奏鸣曲轮转

一个具体的双主题模型。呈示部抵达属调，再现部回到主调。终止必须同时具备
低音 V–I 与高音导音或上主音到主音的证据。展开部保留主题变形记录。
-/

namespace Musiclib.Syntax.Sonata
open Musiclib.Core Musiclib.Syntax.Fugue

abbrev Key := PitchClass12

structure Cadence where
  bassFrom : Key
  bassTo : Key
  sopranoFrom : Key
  sopranoTo : Key
  deriving DecidableEq

abbrev PAC (k : Key) (c : Cadence) := c.bassFrom = k + 7 ∧ c.bassTo = k ∧
  (c.sopranoFrom = k + 11 ∨ c.sopranoFrom = k + 2) ∧ c.sopranoTo = k

structure Theme where
  key : Key
  motive : Subject
  deriving DecidableEq

structure Transition where
  fromKey : Key
  toKey : Key
  pause : Duration
  dominant : Key
  deriving DecidableEq

structure Rotation where
  primary : Theme
  transition : Transition
  secondary : Theme
  closure : Cadence
  closing : Key
  deriving DecidableEq

inductive Region where
  | P (key : Key) | TR (source target : Key) | MC (dominant : Key)
  | S (key : Key) | EEC (c : Cadence) | ESC (c : Cadence) | C (key : Key)
  deriving DecidableEq

def Rotation.trace (r : Rotation) (recap : Bool) : List Region :=
  [.P r.primary.key, .TR r.transition.fromKey r.transition.toKey,
    .MC r.transition.dominant, .S r.secondary.key,
    if recap then .ESC r.closure else .EEC r.closure, .C r.closing]

structure SonataRuleSet where
  secondary : Key → Key
  minPause : Duration

def major : SonataRuleSet := ⟨fun k ↦ k + 7, NNRat.divNat 1 2⟩

abbrev Rotation.Valid (r : Rotation) (R : SonataRuleSet) (home goal : Key) :=
  r.primary.key = home ∧ r.primary.motive ≠ [] ∧
  r.transition.fromKey = home ∧ r.transition.toKey = goal ∧
  0 < r.transition.pause ∧ R.minPause ≤ r.transition.pause ∧
  r.transition.dominant = goal + 7 ∧ r.secondary.key = goal ∧ r.secondary.motive ≠ [] ∧
  PAC r.secondary.key r.closure ∧ r.closing = goal

inductive Phase where
  | primary | transition | caesura | secondary | cadence | closing

def checkCadence (goal : Key) : Bool → Region → Bool
  | false, .EEC c | true, .ESC c => decide (PAC goal c)
  | _, _ => false

def readRegions (home goal : Key) (recap : Bool) : Phase → List Region → Bool
  | _, [] => false
  | .primary, r :: rs => decide (r = .P home) && readRegions home goal recap .transition rs
  | .transition, r :: rs => decide (r = .TR home goal) && readRegions home goal recap .caesura rs
  | .caesura, r :: rs => decide (r = .MC (goal + 7)) && readRegions home goal recap .secondary rs
  | .secondary, r :: rs => decide (r = .S goal) && readRegions home goal recap .cadence rs
  | .cadence, r :: rs => checkCadence goal recap r && readRegions home goal recap .closing rs
  | .closing, r :: rs => decide (r = .C goal) && rs.isEmpty

theorem accepted_trace {home goal : Key} {recap : Bool} {xs : List Region}
    (h : readRegions home goal recap .primary xs = true) :
    ∃ c, PAC goal c ∧ xs = [.P home, .TR home goal, .MC (goal + 7), .S goal,
      if recap then .ESC c else .EEC c, .C goal] := by
  rcases xs with _ | ⟨p, _ | ⟨tr, _ | ⟨mc, _ | ⟨s, _ | ⟨e, _ | ⟨z, rs⟩⟩⟩⟩⟩⟩ <;>
    simp [readRegions] at h
  obtain ⟨rfl, rfl, rfl, rfl, hc, rfl, rfl⟩ := h
  cases recap <;> cases e <;> simp [checkCadence] at hc
  all_goals exact ⟨_, hc, rfl⟩

theorem accepted_recap {home : Key} {xs : List Region}
    (h : readRegions home home true .primary xs = true) :
    .S home ∈ xs ∧ ∃ c, .ESC c ∈ xs ∧ PAC home c := by
  obtain ⟨c, hc, rfl⟩ := accepted_trace h
  exact ⟨by simp, c, by simp, hc⟩

theorem trace_iff (r : Rotation) (home goal : Key) (recap : Bool) :
    readRegions home goal recap .primary (r.trace recap) = true ↔
      r.primary.key = home ∧ r.transition.fromKey = home ∧ r.transition.toKey = goal ∧
      r.transition.dominant = goal + 7 ∧ r.secondary.key = goal ∧ PAC goal r.closure ∧
      r.closing = goal := by
  cases recap <;> simp [readRegions, Rotation.trace, checkCadence, and_assoc]

theorem rotation_valid_iff (r : Rotation) (R : SonataRuleSet) (home goal : Key) (recap : Bool) :
    r.Valid R home goal ↔ readRegions home goal recap .primary (r.trace recap) = true ∧
      r.primary.motive ≠ [] ∧ 0 < r.transition.pause ∧ R.minPause ≤ r.transition.pause ∧
      r.secondary.motive ≠ [] := by
  rw [trace_iff]
  constructor
  · rintro ⟨p, m, f, t, d, l, a, s, n, c, z⟩
    exact ⟨⟨p, f, t, a, s, s ▸ c, z⟩, m, d, l, n⟩
  · rintro ⟨⟨p, f, t, a, s, c, z⟩, m, d, l, n⟩
    exact ⟨p, m, f, t, d, l, a, s, n, s.symm ▸ c, z⟩

inductive Change where
  | inversion (axis : SpelledPitch) | retrograde | augmentation | diminution
  deriving DecidableEq

def develop (s : Subject) : Change → Subject
  | .inversion axis => invert axis s
  | .retrograde => retrograde s
  | .augmentation => augment s
  | .diminution => diminish s

structure Piece where
  home : Key
  exposition : Rotation
  development : List (Key × Change)
  recap : Rotation
  returnBy : Interval
  deriving DecidableEq

def Piece.developed (s : Piece) := s.development.map fun section' ↦
  (section'.1, develop s.exposition.primary.motive section'.2)

abbrev Valid (R : SonataRuleSet) (s : Piece) :=
  s.exposition.Valid R s.home (R.secondary s.home) ∧ R.secondary s.home ≠ s.home ∧
  s.development ≠ [] ∧ (∃ m ∈ s.development, m.1 ≠ s.home) ∧
  s.recap.Valid R s.home s.home ∧ s.recap.primary.motive = s.exposition.primary.motive ∧
  s.exposition.secondary.key + (s.returnBy.chromatic : Key) = s.recap.secondary.key ∧
  s.recap.secondary.motive = remapPitch s.returnBy.applyTo s.exposition.secondary.motive

/-- 逐音沿同一书写音程移动，时值逐项不变。-/
theorem secondary_return {s : Piece} {R : SonataRuleSet} (h : Valid R s) :
    s.recap.secondary.motive.map Prod.snd = s.exposition.secondary.motive.map Prod.snd ∧
    ∀ x ∈ s.exposition.secondary.motive,
      (s.returnBy.applyTo x.1, x.2) ∈ s.recap.secondary.motive ∧
      Interval.between x.1 (s.returnBy.applyTo x.1) = s.returnBy := by
  rw [h.2.2.2.2.2.2.2, remapPitch]
  exact ⟨by simp [Function.comp_def], fun x hx ↦
    ⟨List.mem_map.mpr ⟨x,hx,rfl⟩,Interval.between_applyTo _ _⟩⟩

theorem sonata_principle {s : Piece} {R : SonataRuleSet} (h : Valid R s) :
    s.exposition.secondary.key ≠ s.home ∧ PAC (R.secondary s.home) s.exposition.closure ∧
    s.recap.secondary.key = s.home ∧ PAC s.home s.recap.closure := by
  obtain ⟨e,ne,_,_,r,_,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,eKey,_,eec,_⟩ := e
  obtain ⟨_,_,_,_,_,_,_,rKey,_,esc,_⟩ := r
  exact ⟨eKey.trans_ne ne, eKey ▸ eec, rKey, rKey ▸ esc⟩

def rotation (goal : Key) : Rotation :=
  ⟨⟨0,theme⟩,⟨0,goal,1,goal+7⟩,⟨goal,retrograde theme⟩,⟨goal+7,goal,goal+11,goal⟩,goal⟩

/-- G 调副题上移纯四度，G4 E4 C4 变为 C5 A4 F4。-/
def examplePiece : Piece :=
  ⟨0,rotation 7,[(9,.diminution),(5,.retrograde)],
    { rotation 0 with secondary := ⟨0,remapPitch (Interval.mk 3 5).applyTo (retrograde theme)⟩ },
    ⟨3,5⟩⟩

/-- 保留主调过渡和终止，仅将副题改标 C 调而沿用原音高，无法通过。-/
theorem reject_relabel : ¬ Valid major { examplePiece with recap := rotation 0 } := by
  intro h
  exact (by decide +kernel : (rotation 0).secondary.motive ≠
    remapPitch examplePiece.returnBy.applyTo (rotation 7).secondary.motive) h.2.2.2.2.2.2.2

theorem example_valid : Valid major examplePiece ∧
    ¬ Valid major { examplePiece with recap := rotation 7 } ∧
    ¬ Valid major { examplePiece with recap := { rotation 0 with closure := ⟨7,0,11,4⟩ } } := by
  refine ⟨?_,fun h ↦ ?_,fun h ↦ ?_⟩
  · unfold Valid Rotation.Valid
    repeat' first | apply And.intro | decide +kernel
  · exact (by decide : (7 : Key) ≠ 0) (sonata_principle h).2.2.1
  · exact (by decide : (4 : Key) ≠ 0) (sonata_principle h).2.2.2.2.2.2

theorem valid_traces {s : Piece} {R : SonataRuleSet} (h : Valid R s) :
    readRegions s.home (R.secondary s.home) false .primary (s.exposition.trace false) = true ∧
    readRegions s.home s.home true .primary (s.recap.trace true) = true :=
  ⟨((rotation_valid_iff _ _ _ _ false).mp h.1).1,
   ((rotation_valid_iff _ _ _ _ true).mp h.2.2.2.2.1).1⟩

theorem trace_examples :
    readRegions 0 7 false .primary (examplePiece.exposition.trace false) = true ∧
    readRegions 0 0 true .primary (examplePiece.recap.trace true) = true ∧
    readRegions 0 0 true .primary ((rotation 7).trace true) = false ∧
    readRegions 0 0 true .primary ((rotation 0).trace false) = false ∧
    readRegions 0 0 true .primary
      [.P 0, .TR 0 0, .MC 7, .S 0, .ESC ⟨7,0,11,4⟩, .C 0] = false ∧
    readRegions 0 0 true .primary
      [.P 0, .MC 7, .TR 0 0, .S 0, .ESC ⟨7,0,11,0⟩, .C 0] = false ∧
    readRegions 0 0 true .primary (((rotation 0).trace true).take 5) = false ∧
    readRegions 0 0 true .primary (((rotation 0).trace true) ++ [.C 0]) = false := by
  decide +kernel

end Musiclib.Syntax.Sonata
