import Syntax.Analysis.Register

namespace Musiclib.Syntax.Analysis.InterruptedLine
open Musiclib.Core Musiclib.Syntax.Schenker.SATB
open Musiclib.Syntax.Analysis.Register

def readFrame (xs : List Frame) (i : Fin xs.length) : Frame := xs.get i

def Recognizes (xs : List Frame) (k : Key) : Prop :=
  ∃ positions : Fin 5 → Fin xs.length, StrictMono positions ∧
    Interruption k (readFrame xs (positions 0)) (readFrame xs (positions 1))
      (readFrame xs (positions 2)) (readFrame xs (positions 3)) (readFrame xs (positions 4))

structure IndexCertificate (xs : List Frame) (k : Key) where
  positions : Fin 5 → Fin xs.length
  ordered : StrictMono positions
  interruption : Interruption k (readFrame xs (positions 0)) (readFrame xs (positions 1))
    (readFrame xs (positions 2)) (readFrame xs (positions 3)) (readFrame xs (positions 4))

theorem recognition_iff_indexCertificate {xs : List Frame} {k : Key} :
    Recognizes xs k ↔ Nonempty (IndexCertificate xs k) := by
  constructor
  · rintro ⟨positions, ordered, interruption⟩
    exact ⟨⟨positions, ordered, interruption⟩⟩
  · rintro ⟨certificate⟩
    exact ⟨certificate.positions, certificate.ordered, certificate.interruption⟩

theorem readback {xs : List Frame} {k : Key} (certificate : IndexCertificate xs k)
    (i : Fin 5) :
    readFrame xs (certificate.positions i) = xs.get (certificate.positions i) := rfl

def deletionTarget {xs : List Frame} {k : Key} (certificate : IndexCertificate xs k) :=
  [readFrame xs (certificate.positions 2), readFrame xs (certificate.positions 3),
    readFrame xs (certificate.positions 4)]

def CompleteDeletion {xs : List Frame} {k : Key} (certificate : IndexCertificate xs k) : Prop :=
  Chain xs (deletionTarget certificate)

private theorem ordered_sublist {n : ℕ} (xs : List Frame) (f : Fin n → Frame) :
    (List.ofFn f).Sublist xs ↔ ∃ p : Fin n → Fin xs.length, StrictMono p ∧
      ∀ i, xs.get (p i) = f i := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero =>
      exact ⟨fun _ ↦ ⟨Fin.elim0, fun {i} ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun _ ↦ .slnil⟩
    | succ n =>
      constructor
      · simp [List.ofFn_succ]
      · rintro ⟨p, _⟩
        exact Fin.elim0 (p 0)
  | cons a xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (skip | ⟨rest, take, sub⟩)
      · obtain ⟨p, hp, eq⟩ := (ih f).mp skip
        exact ⟨fun i ↦ (p i).succ, fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr (hp h), eq⟩
      cases n with
      | zero => simp at take
      | succ n =>
        rw [List.ofFn_succ, List.cons.injEq] at take
        obtain ⟨rfl, rfl⟩ := take
        obtain ⟨p, hp, eq⟩ := (ih _).mp sub
        let q : Fin (n+1) → Fin (xs.length+1) := Fin.cases 0 fun i ↦ (p i).succ
        refine ⟨q, ?_, ?_⟩
        · intro i j h
          cases i using Fin.cases <;> cases j using Fin.cases <;> simp [q] at h ⊢
          exact hp h
        · intro i
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact eq i
    · rintro ⟨p, hp, eq⟩
      have drop {m : ℕ} (u : Fin m → Fin n) (mono : StrictMono u)
          (pos : ∀ i, p (u i) ≠ 0) : (List.ofFn fun i ↦ f (u i)).Sublist xs := by
        let q : Fin m → Fin xs.length := fun i ↦ (p (u i)).pred (pos i)
        have next (i) : (q i).succ = p (u i) := Fin.succ_pred _ _
        refine (ih _).mpr ⟨q, ?_, ?_⟩
        · intro i j h
          rw [← Fin.succ_lt_succ_iff, next, next]
          exact hp (mono h)
        · intro i
          change (a :: xs).get (q i).succ = _
          rw [next, eq]
      by_cases zero : ∀ i, p i ≠ 0
      · exact .inl (drop id strictMono_id zero)
      cases n with
      | zero => exact (zero fun i ↦ Fin.elim0 i).elim
      | succ n =>
        have atHead : p 0 = 0 := by
          by_contra ne
          exact zero fun i ↦ (lt_of_lt_of_le (Fin.pos_of_ne_zero ne)
            (hp.monotone (Fin.zero_le i))).ne.symm
        right
        rw [List.ofFn_succ, ← eq 0, atHead, List.get_cons_zero]
        exact ⟨_, rfl, drop Fin.succ (fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
          (fun i ↦ (atHead ▸ hp (Fin.succ_pos i) : (0 : Fin (a :: xs).length) < _).ne.symm)⟩

theorem recognizes_iff_sublist (xs : List Frame) (k : Key) :
    Recognizes xs k ↔ ∃ a b c d e, [a,b,c,d,e].Sublist xs ∧ Interruption k a b c d e := by
  constructor
  · rintro ⟨p, hp, ok⟩
    have sub := (ordered_sublist xs (fun i ↦ readFrame xs (p i))).mpr ⟨p, hp, fun _ ↦ rfl⟩
    exact ⟨_, _, _, _, _, sub, ok⟩
  · rintro ⟨a,b,c,d,e,sub,ok⟩
    obtain ⟨p, hp, eq⟩ := (ordered_sublist xs ![a,b,c,d,e]).mp sub
    refine ⟨p, hp, ?_⟩
    simp only [readFrame, eq]
    exact ok

def detect (xs : List Frame) (k : Key) : Bool :=
  (xs.sublistsLen 5).any fun row ↦ match row with
    | [a,b,c,d,e] => decide (Interruption k a b c d e)
    | _ => false

theorem detect_iff (xs : List Frame) (k : Key) : detect xs k = true ↔ Recognizes xs k := by
  rw [detect, List.any_eq_true, recognizes_iff_sublist]
  constructor
  · rintro ⟨row, mem, ok⟩
    split at ok
    · exact ⟨_, _, _, _, _, (List.mem_sublistsLen.mp mem).1, of_decide_eq_true ok⟩
    · contradiction
  · rintro ⟨a,b,c,d,e,sub,ok⟩
    exact ⟨_, List.mem_sublistsLen.mpr ⟨sub, rfl⟩, decide_eq_true ok⟩

theorem under_insertion {xs ys : List Frame} {k : Key} (sub : xs.Sublist ys)
    (h : Recognizes xs k) : Recognizes ys k := by
  obtain ⟨a,b,c,d,e,original,ok⟩ := (recognizes_iff_sublist xs k).mp h
  exact (recognizes_iff_sublist ys k).mpr ⟨a,b,c,d,e,original.trans sub,ok⟩

namespace Example

private def key : Key := ⟨⟨.C, 0, 3⟩, .major⟩

private def chord (n : ℕ) (ps : Fin 4 → SpelledPitch) : Frame :=
  ⟨n, n + 1, fun i ↦ ⟨n, ps i⟩⟩

private def tonic (n : ℕ) (u : Letter) :=
  chord n ![⟨u, 0, 4⟩, ⟨.G, 0, 3⟩, ⟨.E, 0, 3⟩, ⟨.C, 0, 3⟩]

private def fifth (n : ℕ) (v : Letter) :=
  chord n ![⟨.D, 0, 4⟩, ⟨v, 0, 3⟩, ⟨.G, 0, 3⟩, ⟨.G, 0, 2⟩]

private def raiseSoprano (n : ℕ) (base : Frame) : Frame :=
  ⟨n, n + 1, fun i ↦
    if i = 0 then ⟨n, {(base.part i).pitch with octave := (base.part i).pitch.octave + 1}⟩
    else ⟨n, (base.part i).pitch⟩⟩

def fiveFrames : List Frame :=
  [tonic 0 .E, fifth 1 .B, tonic 2 .E, fifth 3 .B, tonic 4 .C]

def fiveCertificate : IndexCertificate fiveFrames key where
  positions := fun i ↦ ⟨i.val, i.isLt⟩
  ordered := by intro i j hij; exact hij
  interruption := by decide +kernel

theorem fixed_five_recognized : Recognizes fiveFrames key :=
  recognition_iff_indexCertificate.mpr ⟨fiveCertificate⟩

theorem fixed_five_complete : CompleteDeletion fiveCertificate := by
  exact .single (.replace [] [] (.interrupt fiveCertificate.interruption))

def insertedFrames : List Frame :=
  [tonic 0 .E, raiseSoprano 10 (fifth 1 .B), fifth 1 .B, tonic 2 .E,
    raiseSoprano 11 (fifth 3 .B), fifth 3 .B, tonic 4 .C]

def insertedCertificate : IndexCertificate insertedFrames key where
  positions := fun i ↦
    ⟨match i.val with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 5 | _ => 6,
      by fin_cases i <;> simp [insertedFrames]⟩
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  interruption := by decide +kernel

theorem inserted_recognized : Recognizes insertedFrames key :=
  recognition_iff_indexCertificate.mpr ⟨insertedCertificate⟩

theorem inserted_readback :
    [readFrame insertedFrames (insertedCertificate.positions 0),
      readFrame insertedFrames (insertedCertificate.positions 1),
      readFrame insertedFrames (insertedCertificate.positions 2),
      readFrame insertedFrames (insertedCertificate.positions 3),
      readFrame insertedFrames (insertedCertificate.positions 4)] = fiveFrames := by
  rfl

theorem inserted_shifts :
    Shift (raiseSoprano 10 (fifth 1 .B)) (fifth 1 .B) 0 ∧
      Shift (raiseSoprano 11 (fifth 3 .B)) (fifth 3 .B) 0 := by
  decide +kernel

theorem inserted_complete : CompleteDeletion insertedCertificate := by
  change Chain insertedFrames (deletionTarget insertedCertificate)
  let afterFirst := [tonic 0 .E] ++ [fifth 1 .B] ++
    [tonic 2 .E, raiseSoprano 11 (fifth 3 .B), fifth 3 .B, tonic 4 .C]
  let afterSecond := [tonic 0 .E] ++ [fifth 1 .B] ++
    [tonic 2 .E, fifth 3 .B, tonic 4 .C]
  have first : Step insertedFrames afterFirst := by
    exact .replace [tonic 0 .E] [tonic 2 .E, raiseSoprano 11 (fifth 3 .B),
      fifth 3 .B, tonic 4 .C] (.keepRight inserted_shifts.1)
  have second : Step afterFirst afterSecond := by
    dsimp [afterFirst, afterSecond]
    simpa [List.append_assoc] using
      (Step.replace [tonic 0 .E, fifth 1 .B, tonic 2 .E] [tonic 4 .C]
        (.keepRight inserted_shifts.2))
  have third : Step afterSecond (deletionTarget insertedCertificate) := by
    change Step fiveFrames (deletionTarget insertedCertificate)
    rw [← inserted_readback]
    exact .replace [] [] (.interrupt insertedCertificate.interruption)
  exact .tail (.tail (.single first) second) third

private def wrongSupport : List Frame :=
  [tonic 0 .E, fifth 1 .A, tonic 2 .E, fifth 3 .B, tonic 4 .C]

private theorem strictMono_finFive_identity (p : Fin 5 → Fin 5) (h : StrictMono p) :
    p = id := by
  have h01 : (p 0).val < (p 1).val := by
    have h' : p (0 : Fin 5) < p 1 := h (show (0 : Fin 5) < 1 by decide)
    simpa using h'
  have h12 : (p 1).val < (p 2).val := by
    have h' : p (1 : Fin 5) < p 2 := h (show (1 : Fin 5) < 2 by decide)
    simpa using h'
  have h23 : (p 2).val < (p 3).val := by
    have h' : p (2 : Fin 5) < p 3 := h (show (2 : Fin 5) < 3 by decide)
    simpa using h'
  have h34 : (p 3).val < (p 4).val := by
    have h' : p (3 : Fin 5) < p 4 := h (show (3 : Fin 5) < 4 by decide)
    simpa using h'
  funext i
  apply Fin.ext
  fin_cases i <;> simp_all <;> omega

theorem wrong_dominant_support_rejected : ¬ Recognizes wrongSupport key := by
  rintro ⟨positions, ordered, interruption⟩
  change Fin 5 → Fin 5 at positions
  have identity := strictMono_finFive_identity positions ordered
  rw [identity] at interruption
  have noSupport :
      ¬ Interruption key (tonic 0 .E) (fifth 1 .A) (tonic 2 .E) (fifth 3 .B) (tonic 4 .C) := by
    decide +kernel
  exact noSupport (by simpa [wrongSupport, readFrame] using interruption)

end Example
end Musiclib.Syntax.Analysis.InterruptedLine
