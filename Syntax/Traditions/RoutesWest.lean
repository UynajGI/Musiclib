import Syntax.Global.Sayr
import Syntax.Traditions.Turkish
import Syntax.Traditions.Persian

namespace Musiclib.Syntax.Traditions.RoutesWest
open Musiclib.Global.Maqam Musiclib.Syntax.Global.Sayr Modal

variable {g : Grid} {n : ℕ}

def link (R : RuleSet g n) (i j : Fin n) (p : PC g) :=
  (i,j) ∈ R.edges ∧ p ∈ (R.mode i).scale ∧ p ∈ (R.mode j).scale

def via {X : Type} (L : Fin n → Fin n → X → Prop) (z : Fin n) :
    Fin n → List (X × Fin n) → Prop
  | i, [] => i = z
  | i, (p,j) :: xs => L i j p ∧ via L z j xs

theorem transport {X : Type} (R : RuleSet g n) (L : Fin n → Fin n → X → Prop)
    (f : PC g → X) :
    (∀ z i xs, walk R z i xs = true ↔ via L z i (xs.map fun a ↦ (f a.1,a.2))) ↔
    ∀ i j p, link R i j p ↔ L i j (f p) := by
  constructor
  · intro h i j p
    have h' := h j i [(p,j)]
    simpa [link, walk, via] using h'
  · intro h z i xs
    induction xs generalizing i with
    | nil => simp [walk, via]
    | cons a xs ih =>
      obtain ⟨p,j⟩ := a
      change (decide ((i,j) ∈ R.edges ∧ p ∈ (R.mode i).scale ∧
        p ∈ (R.mode j).scale) && walk R z j xs) = true ↔
        L i j (f p) ∧ via L z j (xs.map fun a ↦ (f a.1,a.2))
      rw [Bool.and_eq_true, decide_eq_true_eq, ih]
      exact and_congr (h i j p) Iff.rfl

theorem preserves {X : Type} (R : RuleSet g n) (L : Fin n → Fin n → X → Prop)
    (f : PC g → X) :
    (∀ z i xs, walk R z i xs = true → via L z i (xs.map fun a ↦ (f a.1,a.2))) ↔
    ∀ i j p, link R i j p → L i j (f p) := by
  constructor
  · intro h i j p hp
    exact (h j i [(p,j)] (by simpa [walk, link] using hp)).1
  · intro h z i xs
    induction xs generalizing i with
    | nil => simp [walk, via]
    | cons a xs ih =>
      obtain ⟨p,j⟩ := a
      intro hx
      simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨h i j p hx.1, ih j hx.2⟩

structure Segment (g : Grid) where
  kind : Jins
  base : PC g
  centre : PC g
  pivots : Finset (PC g)
  located : centre ∈ notes g kind base
  inside : ∀ p ∈ pivots, p ∈ notes g kind base

def joins (s t : Segment g) (p : PC g) := p ∈ s.pivots ∧ p ∈ t.pivots

theorem pivot_notes {s t : Segment g} {p : PC g} (h : joins s t p) :
    p ∈ notes g s.kind s.base ∧ p ∈ notes g t.kind t.base :=
  ⟨s.inside p h.1, t.inside p h.2⟩

abbrev Ratio := {q : ℚ // 0 < q}

def ratioLink (R : RuleSet g n) (f : PC g → Ratio) (i j : Fin n) (q : Ratio) :=
  ∃ p, link R i j p ∧ f p = q

theorem ratio_preserves (R : RuleSet g n) (f : PC g → Ratio) (z i : Fin n)
    (xs : List (PC g × Fin n)) (h : walk R z i xs = true) :
    via (ratioLink R f) z i (xs.map fun a ↦ (f a.1,a.2)) :=
  (preserves R (ratioLink R f) f).mpr (fun _ _ p hp ↦ ⟨p,hp,rfl⟩) z i xs h

theorem ratio_exact (R : RuleSet g n) (f : PC g → Ratio) :
    (∀ z i xs, walk R z i xs = true ↔ via (ratioLink R f) z i
      (xs.map fun a ↦ (f a.1,a.2))) ↔
    ∀ i j p q, f p = f q → link R i j p → link R i j q := by
  rw [transport]
  constructor
  · intro h i j p q e hp
    exact (h i j q).mpr ⟨p,hp,e⟩
  · intro h i j q
    refine ⟨fun hq ↦ ⟨q,hq,rfl⟩, ?_⟩
    rintro ⟨p,hp,e⟩
    exact h i j p q e hp

theorem pivot_limits : 10 ∈ (route24.mode 0).scale ∩ (route24.mode 2).scale ∧
    walk route24 2 0 [(10,2)] = false ∧ walk route24 1 0 [(14,1)] = true ∧
    walk route24 2 0 [(14,1)] = false := by decide +kernel

def fifth : Ratio := ⟨3 / 2, by decide +kernel⟩

theorem fifth_paths (f : PC .quarter → Ratio) (g : PC .comma → Ratio)
    (hf : f 14 = fifth) (hg : g 31 = fifth) :
    via (ratioLink route24 f) 1 0 [(fifth,1)] ∧
    via (ratioLink route53 g) 1 0 [(fifth,1)] := by
  constructor
  · exact ⟨⟨14, by unfold link; decide +kernel, hf⟩, rfl⟩
  · exact ⟨⟨31, by unfold link; decide +kernel, hg⟩, rfl⟩

theorem false_pivot (f : PC .quarter → Ratio) (h : f 14 = f 7) :
    via (ratioLink route24 f) 1 0 [(f 7,1)] ∧ walk route24 1 0 [(7,1)] = false := by
  exact ⟨⟨⟨14, by unfold link; decide +kernel, h⟩, rfl⟩, by decide +kernel⟩

def arabic : ℤ → PC .comma := fun x ↦
  if x = 17 then 16 else if x = 48 then 47 else if x = 44 then 40 else x

theorem common (f : ℤ → PC .comma)
    (h : ∀ x ∈ Turkish.rast, f x ∈ rast53.scale)
    (k : ∀ x ∈ Turkish.acemli, f x ∈ rast53.scale)
    {t : ℤ} {a b c : Turkish.Melody} (e : Turkish.seyir t a b c = true) :
    ∀ x ∈ heights (relative t a) ++ heights (relative t b) ++ heights (relative t c),
      f x ∈ rast53.scale := by
  simp only [Turkish.seyir, Turkish.rises, Turkish.returns, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (ha | hb) | hc
  · exact h x (e.1.1.1.2 x ha)
  · exact h x (e.1.2.1.2 x hb)
  · rcases e.2.2 with a' | b'
    · exact h x (a'.1 x hc)
    · exact k x (b'.1 x hc)

theorem coverage : (∀ x ∈ Turkish.rast, arabic x ∈ rast53.scale) ∧
    (∀ x ∈ Turkish.acemli, arabic x ∈ rast53.scale) := by
  rw [Turkish.rast_pitches.1, Turkish.rast_pitches.2.1]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  decide +kernel

def retune (x : ℤ) : ℤ :=
  if x = 17 then 16 else if x = 44 ∨ x = 48 then 47 else x

def adjusted (p : Turkish.Melody) : Turkish.Melody :=
  p.map fun x ↦ ⟨retune x.height, x.duration⟩

theorem durations (p : Turkish.Melody) :
    (adjusted p).map Note.duration = p.map Note.duration ∧ timed (adjusted p) = timed p := by
  simp [adjusted, timed, Function.comp_def]

theorem keep_usul (keys : Turkish.DrumKeys) (n : ℕ) (v : Musiclib.Core.Voice)
    (p : Turkish.Melody) :
    Turkish.accompanied keys n v (adjusted p) = Turkish.accompanied keys n v p := by
  rw [Turkish.accompanied, Turkish.accompanied, (durations p).1, (durations p).2]

theorem retune_tables :
    (∀ x ∈ Turkish.rast, (retune x : PC .comma) ∈ rast53.scale) ∧
    (∀ x ∈ Turkish.acemli, (retune x : PC .comma) ∈ rast53.scale) ∧
    (∀ x ∈ Turkish.rast, ∀ y ∈ Turkish.rast, x < y → retune x < retune y) ∧
    (∀ x ∈ Turkish.acemli, ∀ y ∈ Turkish.acemli, x < y → retune x < retune y) := by
  rw [Turkish.rast_pitches.1, Turkish.rast_pitches.2.1]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals decide +kernel

theorem collision : arabic 44 = arabic 40 ∧ retune 44 > retune 40 ∧
    retune 44 = retune 48 ∧ retune 53 = 53 := by decide +kernel

def contour (r : ℤ → ℤ → Prop) (a z k : ℤ) (xs : List ℤ) :=
  (∀ x ∈ xs, (x : PC .comma) ∈ rast53.scale) ∧ xs.head? = some a ∧
    xs.getLast? = some z ∧ k ∈ xs ∧ xs.Pairwise r

private theorem map_contour {r : ℤ → ℤ → Prop} (table xs : List ℤ) (a z k : ℤ)
    (ok : ∀ x ∈ table, (retune x : PC .comma) ∈ rast53.scale)
    (mono : ∀ x ∈ table, ∀ y ∈ table, r x y → r (retune x) (retune y))
    (inside : ∀ x ∈ xs, x ∈ table) (first : xs.head? = some a)
    (last : xs.getLast? = some z) (anchor : k ∈ xs) (order : xs.Pairwise r) :
    contour r (retune a) (retune z) (retune k) (xs.map retune) := by
  refine ⟨?_, by simp [first], by simp [last], List.mem_map_of_mem anchor, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ok x (inside x hx)
  · clear first last anchor
    rw [List.pairwise_map]
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp inside
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp order
      exact List.pairwise_cons.mpr ⟨fun y hy ↦ mono x hx y (ht y hy) (h₁ y hy), ih ht h₂⟩

theorem common_path {t : ℤ} {a b c : Turkish.Melody} (e : Turkish.seyir t a b c = true) :
    contour (· < ·) 0 31 16 (heights (adjusted (relative t a))) ∧
    contour (· < ·) 31 53 47 (heights (adjusted (relative t b))) ∧
    contour (· > ·) 53 0 47 (heights (adjusted (relative t c))) := by
  have line (p : Turkish.Melody) : heights (adjusted p) = (heights p).map retune := by
    simp [heights, adjusted, Function.comp_def]
  rw [line, line, line]
  simp only [Turkish.seyir, Turkish.rises, Turkish.returns, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨_,ha⟩,a₁,a₂,a₃,a₄⟩,⟨⟨_,hb⟩,b₁,b₂,b₃,b₄⟩⟩,⟨_,c₁,c₂,c₃⟩,hc⟩ := e
  obtain ⟨r,s,u,v⟩ := retune_tables
  refine ⟨map_contour _ _ 0 31 17 r u ha a₁ a₂ a₃ a₄,
    map_contour _ _ 31 53 48 r u hb b₁ b₂ b₃ b₄, ?_⟩
  rcases hc with ⟨inside,h⟩ | ⟨inside,h⟩
  · exact map_contour (r := (· > ·)) _ _ 53 0 48 r
      (fun x hx y hy ↦ u y hy x hx) inside c₁ c₂ h c₃
  · exact map_contour (r := (· > ·)) _ _ 53 0 44 s
      (fun x hx y hy ↦ v y hy x hx) inside c₁ c₂ h c₃

theorem forud_shift (t d : ℤ) (p : Persian.Melody) :
    Persian.forud (t+d) (shift d p) = Persian.forud t p := by simp [Persian.forud]

theorem forud_iff (t : ℤ) (p : Persian.Melody) (ok : Persian.inMode (relative t p) = true)
    (long : 1 < p.length) (last : (heights (relative t p)).getLast? = some 0) :
    Persian.forud t p = true ↔ (heights (relative t p)).Pairwise (· > ·) := by
  have len : (relative t p).length = p.length := by simp [relative, shift]
  simp [Persian.forud, ok, len, long, last]

theorem discriminate (t : ℤ) (ps : List Persian.Melody) (p q : Persian.Melody)
    (ok : Persian.follows t Persian.coreRoute ps = true) :
    Persian.path t ps p ≠ Persian.path t ps q ↔ Persian.forud t p ≠ Persian.forud t q := by
  simp [Persian.path, ok]

def down : Persian.Melody := [⟨8,1⟩,⟨3,1⟩,⟨0,1⟩]
def turn : Persian.Melody := [⟨3,1⟩,⟨8,1⟩,⟨0,1⟩]

theorem order_matters : (classes down).toFinset = (classes turn).toFinset ∧
    (heights down).getLast? = (heights turn).getLast? ∧
    Persian.forud 0 down = true ∧ Persian.forud 0 turn = false := by decide +kernel

inductive Shash where | instrumental | nasrOne | nasrTwo deriving DecidableEq
inductive Muqam where | chong | dastan | meshrep deriving DecidableEq

def expand {A : Type} (xs : List (A × List ℕ)) :=
  xs.flatMap fun a ↦ (a.1, none) :: a.2.map fun t ↦ (a.1, some t)

def headers {A : Type} (ys : List (A × Option ℕ)) :=
  ys.filterMap fun a ↦ if a.2.isNone then some a.1 else none

theorem ordered {A : Type} (xs : List (A × List ℕ)) : headers (expand xs) = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨s,ts⟩ := a
    have empty : headers (ts.map fun t ↦ (s,some t)) = [] := by
      induction ts with
      | nil => rfl
      | cons t ts h => simpa [headers] using h
    unfold headers at empty ih ⊢
    simp only [expand] at ih ⊢
    simp only [List.flatMap_cons, List.cons_append, List.filterMap_cons, List.filterMap_append,
      empty, ih, List.nil_append, List.map_cons] <;> rfl

theorem final_section {A : Type} (xs : List (A × List ℕ)) (a : A) (ts : List ℕ) :
    (headers (expand (xs ++ [(a,ts)]))).getLast? = some a := by simp [ordered]

def fitsCycle (n : ℕ) (ts : List ℕ) := 0 < n ∧ n ∣ ts.sum

theorem cycle_transfer (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (∀ ts, fitsCycle n ts → fitsCycle m ts) ↔ m ∣ n := by
  constructor
  · intro h; simpa using (h [n] ⟨hn, by simp⟩).2
  · exact fun h _ e ↦ ⟨hm, h.trans e.2⟩

theorem final_piece {A : Type} (xs : List (A × List ℕ)) (a : A) (ts : List ℕ) (t : ℕ) :
    (expand (xs ++ [(a,ts)])).getLast? = some (a,some t) ↔ ts.getLast? = some t := by
  cases ts with
  | nil => simp [expand, List.flatMap_append]
  | cons x xs =>
    simp [expand, List.flatMap_append, List.getLast?_append, List.getLast?_cons,
      List.getLast?_map, Option.map]
    cases xs.getLast? <;> simp

structure Suite (A : Type) where
  opening : A
  middle : A
  closing : A
  allowed : A → ℕ → Prop
  lengthOK : ℕ → Prop

def shashForm (cycle : Shash → ℕ) : Suite Shash where
  opening := .instrumental
  middle := .nasrOne
  closing := .nasrTwo
  allowed a t := 0 < t ∧ fitsCycle (cycle a) [t]
  lengthOK _ := True

def muqamForm (cycle : Muqam → ℕ) : Suite Muqam where
  opening := .chong
  middle := .dastan
  closing := .meshrep
  allowed a t := 0 < t ∧ fitsCycle (cycle a) [t]
  lengthOK n := 20 ≤ n ∧ n ≤ 30

namespace Suite
variable {A : Type} (s : Suite A)

def complete (xs : List (A × List ℕ)) :=
  xs.map Prod.fst = [s.opening,s.middle,s.closing] ∧
  (∀ q ∈ xs, q.2 ≠ [] ∧ ∀ t ∈ q.2, s.allowed q.1 t) ∧ s.lengthOK (xs.flatMap Prod.snd).length

theorem finish {xs : List (A × List ℕ)} (h : s.complete xs) :
    headers (expand xs) = [s.opening,s.middle,s.closing] ∧
    ∃ t, s.allowed s.closing t ∧ (expand xs).getLast? = some (s.closing,some t) := by
  refine ⟨(ordered xs).trans h.1, ?_⟩
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, xs = [(s.opening,a),(s.middle,b),(s.closing,c)] := by
    have he := h.1
    rcases xs with _ | ⟨⟨x,a⟩,_ | ⟨⟨y,b⟩,_ | ⟨⟨z,c⟩,xs⟩⟩⟩ <;> simp at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact ⟨a,b,c,rfl⟩
  obtain ⟨hn,ha⟩ := h.2.1 (s.closing,c) (by simp)
  refine ⟨c.getLast hn, ha _ (List.getLast_mem hn), ?_⟩
  exact (final_piece [(s.opening,a),(s.middle,b)] s.closing c _).mpr
    (List.getLast?_eq_getLast_of_ne_nil hn)

end Suite

inductive Refrain where | xona | bozguy deriving DecidableEq

def returnGroup (extra bars : ℕ) : List (Refrain × ℕ) :=
  List.replicate (extra+1) (.xona,bars) ++ [(.bozguy,bars)]

theorem return_group (extra bars : ℕ) :
    (returnGroup extra bars).getLast? = some (.bozguy,bars) ∧
    ((returnGroup extra bars).map Prod.snd).sum = (extra+2) * bars := by
  constructor
  · simp [returnGroup]
  · simp [returnGroup, Nat.succ_mul, add_assoc]

theorem mushkilot (ts : List ℕ) :
    (fitsCycle 16 ts ∧ fitsCycle 24 ts) ↔ fitsCycle 48 ts := by
  unfold fitsCycle
  omega

theorem cycle_limits : ¬ fitsCycle 16 [24] ∧ ¬ fitsCycle 24 [16] ∧
    (expand [(Muqam.chong,[8]),(.dastan,[6]),(.meshrep,[])]).getLast? =
      some (.meshrep,none) := by unfold fitsCycle; decide

theorem suite_counts (n : ℕ) (hn : 0 < n) :
    (shashForm (fun _ ↦ n)).complete
      [(.instrumental,[n]),(.nasrOne,[n]),(.nasrTwo,[n])] ∧
    ¬ (muqamForm (fun _ ↦ n)).complete [(.chong,[n]),(.dastan,[n]),(.meshrep,[n])] := by
  simp [Suite.complete, shashForm, muqamForm, fitsCycle, hn]

theorem muqam_length (n k : ℕ) (hn : 0 < n) :
    (muqamForm (fun _ ↦ n)).complete
      [(.chong,[n]),(.dastan,[n]),(.meshrep,List.replicate (k+1) n)] ↔
    17 ≤ k ∧ k ≤ 27 := by
  simp [Suite.complete, muqamForm, fitsCycle, hn, List.mem_replicate]
  omega

theorem suite_example :
    headers (expand [(Shash.instrumental,[2]),(.nasrOne,[3]),(.nasrTwo,[3])]) =
      [.instrumental,.nasrOne,.nasrTwo] ∧
    headers (expand [(Muqam.chong,[2]),(.dastan,[4]),(.meshrep,[4])]) =
      [.chong,.dastan,.meshrep] ∧ fitsCycle 3 [3] ∧ ¬ fitsCycle 4 [3] := by
  rw [ordered, ordered]
  unfold fitsCycle
  decide

end Musiclib.Syntax.Traditions.RoutesWest
