import Math.Global.Chinese
import Syntax.EastAsia.Gongche

namespace Musiclib.Syntax.EastAsia.Opera
open Musiclib.Global.Chinese

structure Strain where
  title : String
  initial : Char
  continuation : List Char

def cue (a : Strain) : String × Char := (a.title, a.initial)

def garden : List (String × Char) :=
  [("遶地遊", '五'), ("步步嬌", '六'), ("醉扶歸", '合'),
   ("皂羅袍", '合'), ("好姐姐", '六'), ("尾聲", '六')]

def matchesSuite (model : List (String × Char)) (suite : List Strain) : Bool :=
  decide (suite.map cue = model)

def readSuite (shang : ℤ) (suite : List Strain) : Option (List ℤ) :=
  Gongche.readLine .kunqu shang (suite.flatMap fun a ↦ a.initial :: a.continuation)

def vary (f : String → List Char → List Char) (a : Strain) : Strain :=
  { a with continuation := f a.title a.continuation }

theorem variation_cues (model : List (String × Char)) (suite : List Strain)
    (f : String → List Char → List Char) :
    matchesSuite model (suite.map (vary f)) = matchesSuite model suite := by
  have h : cue ∘ vary f = cue := rfl
  simp only [matchesSuite, List.map_map, h]

def openings : List Strain :=
  [⟨"遶地遊", '五', ['工']⟩, ⟨"步步嬌", '六', ['工', '工']⟩, ⟨"醉扶歸", '合', ['四']⟩,
   ⟨"皂羅袍", '合', ['四', '上']⟩, ⟨"好姐姐", '六', ['尺', '工', '尺']⟩,
   ⟨"尾聲", '六', ['五', '六']⟩]

theorem garden_examples :
    matchesSuite garden openings = true ∧ matchesSuite garden openings.reverse = false ∧
    matchesSuite garden (openings.drop 1) = false ∧
    readSuite 62 openings = some [71, 66, 69, 66, 66, 57, 59, 57, 59, 62, 69, 64, 66, 64,
      69, 71, 69] := by decide +kernel

structure Span where
  entry : ℕ
  close : ℕ

def spanFits (period start : ℕ) (s : Span) : Bool :=
  decide (0 < period ∧ s.entry < s.close ∧ s.entry % period = start ∧ s.close % period = 0)

def xipiYuan (s : Span) : Bool := spanFits (banYan 1).length 1 s

def xipiMan (s : Span) : Bool := spanFits (banYan 3).length 2 s

def stretch (s : Span) : Span := ⟨2 * s.entry, 2 * s.close⟩

theorem stretch_xipi (s : Span) : xipiMan (stretch s) = true ↔ xipiYuan s = true := by
  simp only [xipiMan, xipiYuan, spanFits, decide_eq_true_eq]
  change (0 < 4 ∧ 2 * s.entry < 2 * s.close ∧
      (2 * s.entry) % 4 = 2 ∧ (2 * s.close) % 4 = 0) ↔
    (0 < 2 ∧ s.entry < s.close ∧ s.entry % 2 = 1 ∧ s.close % 2 = 0)
  omega

inductive Role where
  | laosheng | dan
  deriving DecidableEq

def erhuangYuan (role : Role) (s : Span) (upper lower : Fin 7) : Bool :=
  let allowed : List (Fin 7) := match role with
    | .laosheng => [0, 2, 5]
    | .dan => [0]
  spanFits (banYan 1).length 0 s && decide (upper ∈ allowed ∧ lower ∈ [1, 4])

theorem dan_subset (s : Span) (a b : Fin 7) (h : erhuangYuan .dan s a b = true) :
    erhuangYuan .laosheng s a b = true := by
  simp only [erhuangYuan, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, by simp only [List.mem_singleton] at h; simp [h.2.1], h.2.2⟩

theorem banshi_examples :
    xipiYuan ⟨1, 8⟩ = true ∧ xipiMan ⟨1, 8⟩ = false ∧ xipiMan ⟨2, 16⟩ = true ∧
    erhuangYuan .laosheng ⟨0, 8⟩ 2 4 = true ∧ erhuangYuan .dan ⟨0, 8⟩ 2 4 = false ∧
    erhuangYuan .dan ⟨0, 8⟩ 0 4 = true ∧ erhuangYuan .dan ⟨1, 8⟩ 0 4 = false := by decide

end Musiclib.Syntax.EastAsia.Opera
