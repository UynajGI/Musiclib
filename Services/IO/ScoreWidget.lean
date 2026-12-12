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

private def box (i : ℕ) (e : TimedEvent) : Html :=
  let x := 40 + pixel e.start
  let height := ((e.pitch.map SpelledPitch.chromatic).getD 60).toNat
  let y := 90 * i + 77 - min 69 (height / 2)
  let w := max 1 (pixel e.stop - pixel e.start - 2)
  let color := if e.pitch.isSome then "#195988" else "#63666a"
  let tooltip := s!"事件 {e.index} · {label e} · {e.start.num}/{e.start.den} 拍起"
  .element "g" #[] #[
    .element "title" #[] #[.text tooltip],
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

#html display Schenker.SATB.R278.score

end Musiclib.ScoreWidget
