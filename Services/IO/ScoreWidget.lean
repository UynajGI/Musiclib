import Syntax.BachSATB
import ProofWidgets.Component.HtmlDisplay

namespace Musiclib.ScoreWidget
open Musiclib.Core Musiclib.Syntax ProofWidgets

private def spelling (p : SpelledPitch) : String :=
  let l := match p.letter with
    | .C => "C" | .D => "D" | .E => "E" | .F => "F" | .G => "G" | .A => "A" | .B => "B"
  let accidental := if p.alter < 0 then '♭' else '♯'
  l ++ String.ofList (List.replicate p.alter.natAbs accidental) ++ toString p.octave

def label (e : TimedEvent) := (e.pitch.map spelling).getD "休止"

def pixel (t : Duration) := 100 * t.num / t.den

def ratio (t : Duration) := s!"{t.num}/{t.den}"

def title (e : TimedEvent) :=
  s!"事件 {e.index} · {label e} · {ratio e.start} 拍起 · 时值 {ratio e.event.duration} 拍"

private def box (i : ℕ) (e : TimedEvent) : Html :=
  let x := 40 + pixel e.start
  let height := ((e.pitch.map SpelledPitch.chromatic).getD 60).toNat
  let y := 90 * i + 77 - min 69 (height / 2)
  let w := max 1 (pixel e.stop - pixel e.start - 2)
  let color := if e.pitch.isSome then "#195988" else "#63666a"
  .element "g" #[("aria-label",.str (title e))] #[
    .element "title" #[] #[.text (title e)],
    .element "rect" #[("x",Lean.toJson x),("y",Lean.toJson y),
      ("width",Lean.toJson w),("height",Lean.toJson 22),
      ("rx",Lean.toJson 3),("fill",.str color)] #[],
    .element "text" #[("x",Lean.toJson (x+4)),("y",Lean.toJson (y+16)),("fill",.str "white"),
      ("fontSize",Lean.toJson 12)] #[.text (if 30 ≤ w then label e else "")]]

private def row (v : Voice) (i : ℕ) : Html :=
  let header := Html.element "text" #[("x",Lean.toJson 4),("y",Lean.toJson (90*i+57)),
      ("fill",.str "currentColor")] #[.text (toString (i+1))]
  .element "g" #[] ((header :: (timeline v).map (box i)).toArray)

def display (s : Score) : Html :=
  let w := 48 + pixel s.duration
  let h := 90 * s.voices.length + 12
  if s.voices.isEmpty then .text "空谱" else
    .element "div" #[("style",Lean.Json.mkObj [("overflowX",.str "auto")])]
      #[.element "svg" #[("width",Lean.toJson w),("height",Lean.toJson h),("role",.str "img"),
        ("aria-label",.str "四分音符为一拍的声部时间线")]
        ((s.voices.zipIdx.map fun p ↦ row p.1 p.2).toArray)]

example : pixel (NNRat.divNat 1 2) = 50 ∧ pixel 1 = 100 ∧
    label ⟨0,0,.note ⟨.C,1,4⟩ 1⟩ ≠ label ⟨0,0,.note ⟨.D,-1,4⟩ 1⟩ ∧
    label ⟨0,0,.rest 1⟩ = "休止" := by decide +kernel

def edgeCases : Score := ⟨[⟨[.rest (NNRat.divNat 1 3),
  .note ⟨.C,1,4⟩ (NNRat.divNat 1 2), .note ⟨.C,1,4⟩ (NNRat.divNat 1 2),
  .note ⟨.D,-1,4⟩ (NNRat.divNat 1 128)]⟩]⟩

private def counts (h : Html) : List ℕ := Id.run do
  let Html.element "div" _ children := h | return []
  let some (Html.element "svg" _ rows) := children[0]? | return []
  return rows.toList.map fun row ↦ match row with
    | Html.element "g" _ events => events.size - 1
    | _ => 0

#guard counts (display Schenker.SATB.R278.score) == [3,5,4,3]
#guard counts (display edgeCases) == [4]
#guard (edgeCases.voices.flatMap timeline).map title ==
  ["事件 0 · 休止 · 0/1 拍起 · 时值 1/3 拍", "事件 1 · C♯4 · 1/3 拍起 · 时值 1/2 拍",
   "事件 2 · C♯4 · 5/6 拍起 · 时值 1/2 拍", "事件 3 · D♭4 · 4/3 拍起 · 时值 1/128 拍"]

#html display Schenker.SATB.R278.score
#html display edgeCases

end Musiclib.ScoreWidget
