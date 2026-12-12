import Syntax.Counterpoint.Fugue
import Syntax.Jazz

namespace Musiclib.Syntax.Styles.Blues
open Musiclib.Core Musiclib.Syntax.Jazz Musiclib.Syntax.Fugue

structure Changes where
  quickIV : Bool
  turnV : Bool
  deriving DecidableEq

abbrev Twelve (home : PC) (v : Changes) (bars : List Chord) :=
  let i : Chord := ⟨home, .dominant7⟩
  let iv : Chord := ⟨home + 5, .dominant7⟩
  let dom : Chord := ⟨home + 7, .dominant7⟩
  bars = [i, if v.quickIV then iv else i, i, i, iv, iv, i, i,
    dom, iv, i, if v.turnV then dom else i]

theorem phrase_heads {home : PC} {v : Changes} {bars : List Chord} (h : Twelve home v bars) :
    bars.length = 12 ∧ bars[0]? = some ⟨home, .dominant7⟩ ∧
      bars[4]? = some ⟨home + 5, .dominant7⟩ ∧ bars[8]? = some ⟨home + 7, .dominant7⟩ := by
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem unique_changes {home : PC} {v w : Changes} {bars : List Chord}
    (h : Twelve home v bars) (k : Twelve home w bars) : v = w := by
  have eq := h.symm.trans k
  have second := congrArg (fun bs : List Chord ↦ bs[1]?) eq
  have last := congrArg (fun bs : List Chord ↦ bs[11]?) eq
  have iv := (show ∀ x : PC, x + 5 ≠ x by decide +kernel) home
  have dom := (show ∀ x : PC, x + 7 ≠ x by decide +kernel) home
  rcases v with ⟨_ | _, _ | _⟩ <;> rcases w with ⟨_ | _, _ | _⟩ <;>
    simp [iv, dom, Ne.symm iv, Ne.symm dom] at second last ⊢

private def cBlues : List Chord :=
  let c : Chord := ⟨0, .dominant7⟩
  let f : Chord := ⟨5, .dominant7⟩
  let g : Chord := ⟨7, .dominant7⟩
  [c, f, c, c, f, f, c, c, g, f, c, g]

theorem quick_turn : Twelve 0 ⟨true, true⟩ cBlues ∧ ¬ Twelve 0 ⟨false, true⟩ cBlues ∧
    ¬ Twelve 0 ⟨true, false⟩ cBlues := by decide +kernel

abbrev BlueDegree (tonic pitch : PC) := pitch - tonic ∈ [3, 6, 10]

abbrev NearCluster (radius : ℕ) (x : ℤ) :=
  (x - 3191).natAbs ≤ radius ∨ (x - 5828).natAbs ≤ radius ∨ (x - 10379).natAbs ≤ radius

abbrev BlueInflection (radius : ℕ) (tonic pitch : ℤ) :=
  NearCluster radius ((pitch - tonic) % 12000)

theorem octave_iff (radius : ℕ) (tonic pitch : ℤ) :
    BlueInflection radius tonic (pitch + 12000) ↔ BlueInflection radius tonic pitch := by
  have h : (pitch + 12000 - tonic) % 12000 = (pitch - tonic) % 12000 := by omega
  unfold BlueInflection
  rw [h]

theorem measured_third : BlueDegree 0 3 ∧ BlueInflection 100 0 3200 ∧
    ¬ BlueInflection 100 0 3000 ∧ ¬ BlueDegree 0 4 := by decide +kernel

abbrev Sounding (line : Subject) := line ≠ [] ∧ ∀ n ∈ line, 0 < n.2

structure Exchange where
  caller : ℕ
  responder : ℕ
  call : Subject
  reply : Subject
  entry : Duration

abbrev Response (window : Duration) (e : Exchange) :=
  e.caller ≠ e.responder ∧ Sounding e.call ∧ Sounding e.reply ∧
  Voice.elapsed (realize e.call).events ≤ e.entry ∧
  e.entry + Voice.elapsed (realize e.reply).events ≤ window

abbrev AAB (window : Duration) (a b c : Exchange) :=
  Response window a ∧ Response window b ∧ Response window c ∧
    a.call = b.call ∧ a.call ≠ c.call

theorem response_fits {window : Duration} {e : Exchange} (h : Response window e) :
    Voice.elapsed ((realize e.call).events ++ (realize e.reply).events) ≤ window := by
  rw [Voice.elapsed_append]
  refine le_trans ?_ h.2.2.2.2
  rw [← NNRat.coe_le_coe, NNRat.coe_add, NNRat.coe_add, Rat.add_le_add_right, NNRat.coe_le_coe]
  exact h.2.2.2.1

private def trade : Exchange :=
  ⟨0, 1, [(⟨.E, -1, 4⟩, 4), (⟨.C, 0, 4⟩, 4)], [(⟨.G, 0, 3⟩, 2), (⟨.C, 0, 4⟩, 6)], 8⟩

theorem call_and_fill : AAB 16 trade trade { trade with call := trade.reply } ∧
    ¬ Response 16 { trade with entry := 7 } ∧ ¬ Response 16 { trade with entry := 9 } := by
  decide +kernel

end Musiclib.Syntax.Styles.Blues
