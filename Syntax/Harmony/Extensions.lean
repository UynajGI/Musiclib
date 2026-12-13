import Syntax.Language
import Syntax.Harmony.Chromatic

namespace Musiclib.Syntax.Harmony.Extensions
open Musiclib.Core Functional

inductive Token where
  | triad (c : Triad)
  | marked (a : Harmony.Analysis)
  deriving DecidableEq

def level (k : Key) : Token → ℕ
  | .triad _ => if k.mode = .major then 0 else 1
  | .marked a => match a.kind with
    | .borrowed _ _ => 5
    | .applied _ _ => 4
    | .natural _ .seventh | .primary .V7 | .primary .viiHalfDim7 | .primary .viiDim7 => 3
    | _ => if a.inversion = .root then 1 else 2

def terminal (k : Key) (f : Region) : Token → Bool
  | .triad c => decide (KeyRealizes k f c)
  | .marked a => match a.kind with
    | .applied _ _ | .neapolitan | .augmented _ => false
    | _ => decide (a.key = k) && a.valid && a.kind.region k == some f

def single (k : Key) (f : Region) : MusicTree Token → Bool
  | .event x => terminal k f x
  | _ => false

def secondary (k : Key) (f : Region) : MusicTree Token → MusicTree Token → Bool
  | .event (.marked a), .event (.marked b) => match a.kind with
    | .applied _ _ => decide (a.key = k) && connects a b && terminal k f (.marked b)
    | _ => false
  | _, _ => false

def reads (k : Key) : MusicTree Token → Region → Bool
  | .event x, f => terminal k f x
  | .join side l r, f =>
    (reads k l f && reads k r f) ||
    (decide (side = .right ∧ f = .tonic) && reads k l .dominant && single k .tonic r) ||
    (decide (side = .right ∧ f = .dominant) && reads k l .predominant && single k .dominant r) ||
    (decide (side = .left ∧ f = .tonic) && reads k l .tonic && reads k r .dominant) ||
    (decide (side = .right) && secondary k f l r)

def check (n : ℕ) (k : Key) (t : MusicTree Token) (f : Region) : Bool :=
  t.surface.all (fun x ↦ decide (level k x ≤ n)) && reads k t f

theorem check_iff (n : ℕ) (k : Key) (t : MusicTree Token) (f : Region) :
    check n k t f = true ↔ (∀ x ∈ t.surface, level k x ≤ n) ∧ reads k t f = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

theorem embed {m n : ℕ} {k : Key} {t : MusicTree Token} {f : Region} (le : m ≤ n)
    (h : check m k t f = true) : check n k t f = true := by
  rw [check_iff] at h ⊢
  exact ⟨fun x hx ↦ (h.1 x hx).trans le, h.2⟩

theorem old_readings {m n : ℕ} {k : Key} {xs : List Token} (le : m ≤ n)
    (old : ∀ x ∈ xs, level k x ≤ m) (f : Region) :
    {t : MusicTree Token | t.surface = xs ∧ check m k t f = true} =
      {t : MusicTree Token | t.surface = xs ∧ check n k t f = true} := by
  ext t
  constructor
  · exact fun h ↦ ⟨h.1, embed le h.2⟩
  · rintro ⟨eq, h⟩
    exact ⟨eq, (check_iff ..).mpr ⟨by rw [eq]; exact old, ((check_iff ..).mp h).2⟩⟩

def lift : MusicTree Triad → MusicTree Token
  | .event c => .event (.triad c)
  | .join s l r => .join s (lift l) (lift r)

theorem surface_lift (t : MusicTree Triad) : (lift t).surface = t.surface.map Token.triad := by
  induction t <;> simp [lift, MusicTree.surface, *]

theorem original (p : SpelledPitch) (t : MusicTree Triad) (f : Region) :
    reads ⟨p, .major⟩ (lift t) f = recognize p t f := by
  induction t generalizing f with
  | event => rfl
  | join s l r il ir =>
    simp only [lift, reads, recognize, il, ir]
    cases l <;> cases r <;> simp only [lift, secondary, Bool.and_false, Bool.or_false] <;> rfl

theorem conservative (n : ℕ) (p : SpelledPitch) (t : MusicTree Triad) (f : Region) :
    check n ⟨p, .major⟩ (lift t) f = true ↔ Derives p f t := by
  rw [check_iff, original, recognize_iff, surface_lift]
  exact and_iff_right (by simp [level])

private def marked (k : Key) (kind : Kind) (i : Inversion) : MusicTree Token :=
  .event (.marked ⟨k, kind, i⟩)

open Harmony.Examples in
theorem new_readings :
    let minor : MusicTree Token := .event (.triad ⟨⟨.C,0,4⟩, ⟨.E,-1,4⟩, ⟨.G,0,4⟩⟩)
    let sixth := marked cMajor (.natural 0 .triad) .first
    let seventh := marked cMajor (.primary .V7) .third
    let applied := MusicTree.join .right (marked cMajor (.applied 4 .V7) .root)
      (marked cMajor (.natural 4 .triad) .root)
    let mixture := marked cMajor (.borrowed 0 .triad) .root
    check 0 cMinor minor .tonic = false ∧ check 1 cMinor minor .tonic = true ∧
    check 1 cMajor sixth .tonic = false ∧ check 2 cMajor sixth .tonic = true ∧
    check 2 cMajor seventh .dominant = false ∧ check 3 cMajor seventh .dominant = true ∧
    check 3 cMajor applied .dominant = false ∧ check 4 cMajor applied .dominant = true ∧
    check 4 cMajor mixture .tonic = false ∧ check 5 cMajor mixture .tonic = true ∧
    (Kind.borrowed 0 .triad).tones cMajor = (Kind.natural 0 .triad).tones cMinor ∧
    check 5 cMajor (.join .right (marked cMajor (.applied 4 .V7) .root)
      (marked cMajor (.natural 0 .triad) .root)) .tonic = false := by decide +kernel

theorem plagal :
    let p := Functional.Examples.cMajor
    let k := Harmony.Examples.cMajor
    let iv := Functional.Examples.chordIV
    let i := Functional.Examples.chordI
    (∀ n, check n k (lift (.join .right (.event iv) (.event i))) .tonic = false) ∧
    analyses p .tonic [iv, i] = [] ∧
    (Kind.natural 3 .triad).tones k = [iv.bass, iv.middle, iv.soprano] ∧
    (Kind.natural 0 .triad).tones k = [i.bass, i.middle, i.soprano] ∧
    cadence .plagal ⟨k, .natural 3 .triad, .root⟩ ⟨k, .natural 0 .triad, .root⟩
      i.soprano = true := by
  refine ⟨fun n ↦ ?_, analyses_examples.2.1, ?_⟩
  · apply Bool.eq_false_iff.mpr
    exact fun h ↦ Functional.Examples.excludesDirectPlagal ((conservative n _ _ _).mp h)
  · decide +kernel

end Musiclib.Syntax.Harmony.Extensions
