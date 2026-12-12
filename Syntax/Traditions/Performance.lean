import Syntax.Global.Raga
import Syntax.Global.Sayr
import Syntax.Traditions.Persian
import Syntax.Traditions.Turkish
import Syntax.Traditions.WestAfrica
import Syntax.Traditions.Clave
import Math.Global.Gamelan

namespace Musiclib.Syntax.Traditions
open Musiclib.Core Musiclib.Global

namespace IndianForm
open Musiclib.Syntax.Global.Raga Musiclib.Global.Indian

def tihai (r : RuleSet) (t : Tala) (gap : ℕ) (opening closing : List Degree)
    (played : List (Option Degree)) : Bool :=
  let stroke := closing.map some
  let rest := List.replicate gap none
  accepts r opening && legal r closing && closing.getLast? == some 0 &&
    decide (NextSam t.period closing.length gap) &&
    played == stroke ++ rest ++ stroke ++ rest ++ stroke

theorem sam {r : RuleSet} {t : Tala} {gap : ℕ} {a b : List Degree} {xs : List (Option Degree)}
    (h : tihai r t gap a b xs = true) : OnSam t.period b.length gap :=
  tihai_mod (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2)

theorem return_phrase :
    let a : List Degree := [0,6,9,13,18,16,13,9,6,4,0]
    let b : List Degree := [13,9,6,4,0]
    let x := b.map some
    let ys := x ++ [none] ++ x ++ [none] ++ x
    tihai bhimpalasi teentaal 1 a b ys = true ∧ tihai bhimpalasi jhaptal 1 a b ys = false ∧
    tihai bhimpalasi teentaal 1 a b (ys.drop 1) = false := by decide +kernel

end IndianForm

namespace ArabicForm
open Musiclib.Syntax.Global.Sayr Musiclib.Global.Maqam Modal

structure Section where
  mode : Fin 3
  notes : Phrase .quarter
  pulses : List Duration

def sound (s : Section) : Bool :=
  !s.notes.isEmpty && timed s.notes && s.pulses.all (fun d ↦ decide (0 < d)) &&
    (s.notes.map Note.duration).sum == s.pulses.sum &&
    (classes s.notes).all fun p ↦ decide (p ∈ (route24.mode s.mode).scale)

def join (a b : Section) : Bool :=
  (classes a.notes).getLast?.any fun p ↦ (classes b.notes).head? == some p &&
    walk route24 b.mode a.mode [(p,b.mode)]

def sayr (xs : List Section) : Bool :=
  (xs.map Section.mode) == [0,1,2,0] && xs.all sound &&
    (xs.zip xs.tail).all (fun p ↦ join p.1 p.2) &&
    xs.getLast?.any (fun s ↦ (classes s.notes).getLast? == some 0)

theorem pivot_in_score :
    let part := fun (i : Fin 3) (a b : ℤ) ↦ Section.mk i [⟨a,1⟩,⟨b,1⟩] [1,1]
    let line := fun p ↦ [part 0 0 14,part 1 p 10,part 2 10 0,part 0 0 0]
    sayr (line 14) = true ∧ sayr (line 10) = false := by decide +kernel

end ArabicForm

namespace Persian

def returnCycle (k : ℤ) (ps : List Melody) (cadence : Melody) (spans : List Duration) : Bool :=
  path k ps cadence && spans == (ps ++ [cadence]).map (fun p ↦ (p.map Modal.Note.duration).sum) &&
    ps.getLast?.any (fun last ↦ (Modal.heights last).getLast? == (Modal.heights cadence).head?)

theorem joined_forud :
    let a : Melody := [17,14,17,14,17,14,17,0,17,0].map fun i ↦ ⟨i,1⟩
    let b : Melody := [⟨3,1⟩,⟨8,2⟩]
    let c : Melody := [⟨14,1⟩,⟨17,3⟩]
    let d : Melody := [⟨17,1⟩,⟨8,1⟩,⟨0,2⟩]
    returnCycle 0 [a,b,c] d [10,3,4,4] = true ∧
    returnCycle 0 [a,b,c] d [10,4,3,4] = false ∧
    returnCycle 0 [a,b,c] [⟨14,1⟩,⟨8,1⟩,⟨0,2⟩] [10,3,4,4] = false := by decide +kernel

end Persian

namespace Turkish

def suite (k : ℤ) (drums : DrumKeys) (a b c : Melody) (parts : List Voice) : Bool :=
  seyir k a b c && match parts with
  | [x,y,z] => accompanied drums 1 x a && accompanied drums 1 y b && accompanied drums 1 z c
  | _ => false

theorem two_rasts :
    let keys : DrumKeys := ⟨⟨.C,0,3⟩,⟨.D,0,3⟩,⟨.E,0,3⟩,by decide⟩
    let p := fun (ns : List ℤ) ↦ ns.map fun n ↦ (⟨n,1⟩ : Modal.Note .comma)
    let score := fun n ↦ suite 0 keys (p [0,9,n,31]) (p [31,40,48,53]) (p [53,44,31,0])
      (List.replicate 3 ⟨cycles keys 1⟩)
    score 17 = true ∧ score 16 = false ∧ (16 : Maqam.PC .comma) ∈ Maqam.rast53.scale ∧
    (17 : Maqam.PC .comma) ∉ Maqam.rast53.scale := by decide +kernel

end Turkish

def melody (v : Voice) : List PitchClass12 := v.events.filterMap fun e ↦ match e with
  | .note p _ => some p.pitchClass
  | .rest _ => none

def WestAfrica.response (unit : Duration) (lead chorus : Voice) (shift : PitchClass12) : Bool :=
  WestAfrica.echo unit lead chorus && melody chorus == (melody lead).map (· + shift)

theorem pitched_response :
    let call : Voice := ⟨[.note ⟨.C,0,4⟩ 2,.note ⟨.E,0,4⟩ 1,.rest 9]⟩
    let reply : Voice := ⟨[.rest 6,.note ⟨.G,0,4⟩ 2,.note ⟨.B,0,4⟩ 1,.rest 3]⟩
    WestAfrica.response 1 call reply 7 = true ∧ WestAfrica.response 1 call reply 5 = false := by
  decide +kernel

def Clave.refrain (p : Pulse.Pattern 16) (a b : Voice) (sections : List (Voice × Voice)) : Bool :=
  melody a != melody b && !(melody a).isEmpty && !(melody b).isEmpty &&
    sections.map Prod.snd == [a,b,a] && sections.all fun x ↦
      Clave.plays p x.1 && Pulse.spans (NNRat.divNat 1 2) 16 x.2

theorem recurring_son :
    let hit := fun n ↦ Event.note ⟨.A,0,4⟩ (NNRat.divNat n 2)
    let v : Voice := ⟨[hit 3,hit 3,hit 4,hit 2,hit 4]⟩
    let a : Voice := ⟨[.note ⟨.D,0,4⟩ 4,.note ⟨.C,0,4⟩ 4]⟩
    let b : Voice := ⟨[.note ⟨.E,0,4⟩ 4,.note ⟨.D,0,4⟩ 4]⟩
    let xs := [(v,a),(v,b),(v,a)]
    Clave.refrain Clave.son a b xs = true ∧ Clave.refrain Clave.rumba a b xs = false := by
  decide +kernel

namespace Interlock
open Musiclib.Global.Gamelan

def cycle {n : ℕ} [NeZero n] {m : ℕ} (tun : Tuning m) (a b line : Part n (Fin m))
    (cadences : List (ZMod n × ℕ)) : Bool :=
  !cadences.isEmpty && decide (∀ i, (a i = none ∨ b i = none) ∧ (a i <|> b i) = line i) &&
    cadences.all (fun x ↦ (line x.1).any fun d ↦ tun.cents d == x.2)

theorem slendro_cycle :
    let line : Part 4 (Fin 5) := fun i ↦ some ⟨i.val % 5,Nat.mod_lt _ (by decide)⟩
    let mask := fun i : ZMod 4 ↦ decide (i.val % 2 = 0)
    let a := polos mask line
    let b := sangsih mask line
    cycle slendro a b line [(1,228),(3,728)] = true ∧
    cycle slendro a b line [(1,240),(3,720)] = false ∧
    cycle slendro a a line [(1,228),(3,728)] = false := by decide +kernel

def centOffsets {n : ℕ} (tun : Tuning n) (step : ℕ) : List ℤ :=
  List.ofFn fun i : Fin n ↦ (tun.cents i : ℤ) - (step * i.val : ℕ)

theorem measured_offsets : centOffsets slendro 240 = [0,-12,4,8,0] ∧
    centOffsets pelog 171 = [0,-34,104,62,3,-35,72] ∧
    centOffsets slendro 240 ≠ List.replicate 5 0 := by decide +kernel

end Interlock

namespace Clave

def changes (a b : Pulse.Pattern 16) := (a \ b, b \ a)

theorem changed_attacks : changes son rumba = ({6},{7}) ∧
    changes (swapBars son) (swapBars rumba) = ({14},{15}) ∧
    changes son rumba ≠ changes rumba son := by decide +kernel

end Clave
end Musiclib.Syntax.Traditions
