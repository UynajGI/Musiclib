import Syntax.EastAsia.Practice
import Syntax.EastAsia.Versions

namespace Musiclib.Syntax.EastAsia

namespace Opera

structure Lyric where
  title : String
  lines : List (List (Char × List Char))

def underlay (s : Strain) (text : List (List Char)) (l : Lyric) : Prop :=
  l.title = s.title ∧ l.lines.map (List.map Prod.fst) = text ∧
  (∀ line ∈ l.lines, line ≠ [] ∧ ∀ g ∈ line, g.2 ≠ []) ∧
  l.lines.flatten.flatMap Prod.snd = s.initial :: s.continuation

theorem two_syllables (s : Strain) (a b : Char) (x y : List Char) :
    underlay s [[a,b]] ⟨s.title, [[(a,x),(b,y)]]⟩ ↔
      x ≠ [] ∧ y ≠ [] ∧ x ++ y = s.initial :: s.continuation := by
  simp [underlay]
  grind

def robe (gs : List (Char × List Char)) : Lyric := ⟨"皂羅袍", [gs]⟩

theorem robe_grouping :
    let s : Strain := ⟨"皂羅袍", '合', ['四','上']⟩
    let t := [['原','來']]
    let a := robe [('原',['合']), ('來',['四','上'])]
    let b := robe [('原',['合','四']), ('來',['上'])]
    underlay s t a ∧ underlay s t b ∧ a.lines ≠ b.lines ∧
      ¬ underlay s t (robe [('原',['合','四','上']), ('來',[])]) := by
  simp [underlay, robe]
  grind

structure Meter where
  period : ℕ
  start : ℕ
  accents : List ℕ

structure Verse where
  span : Span
  slots : List (Char × ℕ)

def sings (m : Meter) (text : List Char) (v : Verse) : Prop :=
  spanFits m.period m.start v.span = true ∧ v.slots.map Prod.fst = text ∧
  (v.slots.map Prod.snd).Pairwise (· < ·) ∧
  (v.slots.map Prod.snd).head? = some v.span.entry ∧
  (v.slots.map Prod.snd).getLast? = some v.span.close ∧
  v.slots.map (fun x ↦ x.2 % m.period) = m.accents

def Meter.expand (m : Meter) (k : ℕ) : Meter :=
  ⟨k * m.period, k * m.start, m.accents.map (k * ·)⟩

def Verse.expand (v : Verse) (k : ℕ) : Verse :=
  ⟨dilate k v.span, v.slots.map (fun x ↦ (x.1, k * x.2))⟩

theorem sings_expand (m : Meter) (text : List Char) (v : Verse) (k : ℕ) (hk : 0 < k) :
    sings (m.expand k) text (v.expand k) ↔ sings m text v := by
  have span := bars k m.period m.start hk v.span []
  simp only [List.not_mem_nil, false_implies, implies_true, and_true] at span
  have cancel : Function.Injective (fun n : ℕ ↦ k * n) := fun _ _ h ↦
    (Nat.mul_right_inj hk.ne').mp h
  have eq (x : Option ℕ) (n : ℕ) : x.map (k * ·) = some (k * n) ↔ x = some n := by
    cases x <;> simp [Nat.mul_right_inj hk.ne']
  have slots : (v.expand k).slots.map Prod.snd = (v.slots.map Prod.snd).map (k * ·) := by
    simp [Verse.expand, Function.comp_def]
  have glyphs : (v.expand k).slots.map Prod.fst = v.slots.map Prod.fst := by
    simp [Verse.expand, Function.comp_def]
  have residue : (v.expand k).slots.map (fun x ↦ x.2 % (m.expand k).period) =
      (v.slots.map (fun x ↦ x.2 % m.period)).map (k * ·) := by
    simp [Verse.expand, Meter.expand, Function.comp_def, Nat.mul_mod_mul_left]
  unfold sings
  rw [slots, glyphs, residue, List.head?_map, List.getLast?_map, List.pairwise_map]
  simp only [Meter.expand, show (v.expand k).span = dilate k v.span from rfl, span,
    Nat.mul_lt_mul_left hk, show (dilate k v.span).entry = k * v.span.entry from rfl,
    show (dilate k v.span).close = k * v.span.close from rfl, eq, cancel.list_map.eq_iff]

def turn (m n : Meter) (gap : ℕ) (a b : List Char) (x y : Verse) : Prop :=
  sings m a x ∧ sings n b y ∧ x.span.close + gap = y.span.entry ∧ m.period ≠ n.period

theorem turn_expand (m n : Meter) (gap : ℕ) (a b : List Char) (x y : Verse) (k : ℕ)
    (hk : 0 < k) :
    turn (m.expand k) (n.expand k) (k * gap) a b (x.expand k) (y.expand k) ↔
      turn m n gap a b x y := by
  unfold turn
  rw [sings_expand m a x k hk, sings_expand n b y k hk]
  simp only [Verse.expand, Meter.expand, dilate, ← Nat.mul_add, Nat.mul_right_inj hk.ne', ne_eq]

theorem xipi_gap (gap : ℕ) :
    (∃ x y, xipiMan x = true ∧ xipiYuan y = true ∧ x.close + gap = y.entry) ↔
      gap % 2 = 1 := by
  simp only [xipiMan, xipiYuan, spanFits, decide_eq_true_eq,
    show (Musiclib.Global.Chinese.banYan 3).length = 4 by rfl,
    show (Musiclib.Global.Chinese.banYan 1).length = 2 by rfl]
  constructor
  · rintro ⟨x, y, hx, hy, he⟩
    omega
  · intro h
    exact ⟨⟨2,4⟩, ⟨4 + gap,5 + gap⟩, by dsimp; omega⟩

def pickingSlow : Verse :=
  ⟨⟨2,8⟩, [('携',2),('籃',3),('獨',4),('出',5),('採',6),('奇',7),('花',8)]⟩

def pickingPlain : Verse :=
  ⟨⟨9,18⟩, [('捲',9),('長',10),('袖',11),('把',12),('花',13),('鐮',14),('輕',15),
    ('輕',16),('舉',17),('起',18)]⟩

def caHua (gap : ℕ) (v : Verse) :=
  turn ⟨4,2,[2,3,0,1,2,3,0]⟩ ⟨2,1,[1,0,1,0,1,0,1,0,1,0]⟩ gap
    "携籃獨出採奇花".toList "捲長袖把花鐮輕輕舉起".toList pickingSlow v

theorem caHua_iff (gap : ℕ) : caHua gap pickingPlain ↔ gap = 1 := by
  have witness : caHua 1 pickingPlain := by
    unfold caHua turn sings
    decide +kernel
  exact ⟨fun h ↦ by have e : 8 + gap = 9 := h.2.2.1; omega, by rintro rfl; exact witness⟩

theorem caHua_displaced (gap : ℕ) :
    ¬ caHua gap {pickingPlain with slots := ('捲',10) :: pickingPlain.slots.tail} := by
  intro h
  exact (by decide : (10 : ℕ) ≠ 9) (Option.some.inj h.2.1.2.2.2.1)

end Opera

namespace Gugak

def cell (xs : List ℚ) := (∀ d ∈ xs, 0 < d) ∧ xs.sum = 1

theorem attacks_append (t : ℚ) (xs ys : List ℚ) :
    attacks t (xs ++ ys) = attacks t xs ++ attacks (t + xs.sum) ys := by
  induction xs generalizing t with
  | nil => simp [attacks]
  | cons x xs ih => simp [attacks, ih, add_assoc]

theorem attack_bounds (t x : ℚ) (xs : List ℚ) (h : ∀ d ∈ xs, 0 < d)
    (hx : x ∈ attacks t xs) : t ≤ x ∧ x < t + xs.sum := by
  induction xs generalizing t with
  | nil => simp [attacks] at hx
  | cons a xs ih =>
    have ha := h a (by simp)
    have hs : ∀ d ∈ xs, 0 < d := fun d hd ↦ h d (by simp [hd])
    rw [attacks, List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with rfl | hx
    · have hp : 0 ≤ xs.sum := List.sum_nonneg fun d hd ↦ (hs d hd).le
      constructor <;> linarith
    · have hp := ih (t + a) hs hx
      constructor <;> linarith

theorem merge_cell (t : ℚ) (pre mid post : List ℚ) (a : ℚ)
    (h : cell (pre ++ (a :: mid) ++ post)) :
    cell (pre ++ [a + mid.sum] ++ post) ∧
    ∀ x, x ∈ attacks t (pre ++ [a + mid.sum] ++ post) ↔
      x ∈ attacks t (pre ++ (a :: mid) ++ post) ∧
      x ∉ attacks (t + pre.sum + a) mid := by
  have hp : ∀ d ∈ pre, 0 < d := fun d hd ↦ h.1 d (by simp [hd])
  have ha := h.1 a (by simp)
  have hm : ∀ d ∈ mid, 0 < d := fun d hd ↦ h.1 d (by simp [hd])
  have hq : ∀ d ∈ post, 0 < d := fun d hd ↦ h.1 d (by simp [hd])
  constructor
  · constructor
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with (hd | rfl) | hd
      · exact hp d hd
      · exact add_pos_of_pos_of_nonneg ha (List.sum_nonneg fun y hy ↦ (hm y hy).le)
      · exact hq d hd
    · simpa only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] using h.2
  intro x
  simp only [attacks_append, List.sum_append, List.sum_cons, List.sum_nil, add_zero, attacks,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hx
    refine ⟨by tauto, ?_⟩
    intro hi
    have inner := attack_bounds _ _ _ hm hi
    rcases hx with (hx | hx) | hx
    · have outside := attack_bounds _ _ _ hp hx
      linarith
    · linarith
    · have outside := attack_bounds _ _ _ hq hx
      linarith
  · tauto

theorem split_beat :
    cell [1/4,1/6,1/3,1/4] ∧ cell [1/4,1/2,1/4] ∧
    attacks 0 [1/4,1/6,1/3,1/4] = [0,1/4,5/12,3/4] ∧
    attacks 0 [1/4,1/2,1/4] = [0,1/4,3/4] ∧ ¬ cell [0,1] := by
  norm_num [cell, attacks]

open Musiclib.Core

inductive Wire where
  | mu | gigwae | dae | mun | gwaesang | yu
  deriving DecidableEq

inductive Name where
  | «黃» | «大» | «夾» | «林» | «夷» | «潢» | «汰» | «浹» | «仲» | «南» | «無»
  deriving DecidableEq

def Name.pc : Name → PitchClass12
  | .«黃» | .«潢» => 0
  | .«大» => 1
  | .«汰» => 2
  | .«夾» | .«浹» => 3
  | .«仲» => 5
  | .«林» => 7
  | .«夷» => 8
  | .«南» => 9
  | .«無» => 10

structure Chart where
  gung : Name
  loose : Wire → Name

def palpal : Chart := ⟨.«潢», fun
  | .gwaesang | .yu => .«林»
  | _ => .«黃»⟩

def naksi : Chart := ⟨.«夷», fun
  | .dae => .«大»
  | .mun => .«夾»
  | _ => .«夷»⟩

def ujo : Chart := ⟨.«夷», fun
  | .gwaesang | .yu => .«夾»
  | _ => .«夷»⟩

theorem tuning_ambiguity : naksi.gung = ujo.gung ∧ naksi.loose .dae ≠ ujo.loose .dae ∧
    palpal.loose .mu = palpal.loose .mun ∧ palpal.gung ≠ palpal.loose .mu ∧
    palpal.gung.pc = (palpal.loose .mu).pc := by decide +kernel

inductive Place (n : ℕ) where
  | loose (wire : Wire)
  | stopped (wire : Wire) (fret : Fin n)
  deriving DecidableEq

variable {n : ℕ}

def readPlace (c : Chart) (table : Wire → Fin n → Option Name) : Place n → Option Name
  | .loose w => some (c.loose w)
  | .stopped w i => table w i

def readDegree (c : Chart) (table : Wire → Fin n → Option Name) (m : Mode) (x : Place n) :=
  (readPlace c table x).bind fun y ↦ degree m c.gung.pc y.pc

theorem degree_iff (m : Mode) (g p : PitchClass12) (i : Fin 5) :
    degree m g p = some i ↔ pitch m g i = p := by
  constructor
  · intro h
    unfold degree at h
    have he := List.find?_some h
    have e : offset m i = p - g := of_decide_eq_true he
    rw [pitch, add_comm, eq_sub_iff_add_eq.mp e]
  · rintro rfl
    exact degree_pitch m g i

theorem readDegree_iff (c : Chart) (table : Wire → Fin n → Option Name) (m : Mode)
    (x : Place n) (i : Fin 5) : readDegree c table m x = some i ↔
      ∃ y, readPlace c table x = some y ∧ pitch m c.gung.pc i = y.pc := by
  simp [readDegree, Option.bind_eq_some_iff, degree_iff]

theorem palpal_names :
    [Name.«潢»,.«汰»,.«仲»,.«林»,.«南»].map Name.pc =
      (List.finRange 5).map (pitch .pyeongjo palpal.gung.pc) ∧
    [Name.«潢»,.«浹»,.«仲»,.«林»,.«無»].map Name.pc =
      (List.finRange 5).map (pitch .gyemyeonjo palpal.gung.pc) := by
  decide +kernel

theorem palpal_reading (table : Wire → Fin n → Option Name) (j : Fin n) :
    readDegree palpal table .pyeongjo (.loose .yu) = some 3 ∧
    readDegree palpal table .gyemyeonjo (.loose .yu) = some 3 ∧
    (table .yu j = some .«汰» →
      readDegree palpal table .pyeongjo (.stopped .yu j) = some 1 ∧
      readDegree palpal table .gyemyeonjo (.stopped .yu j) = none) := by
  refine ⟨?_, ?_, ?_⟩
  · exact degree_pitch .pyeongjo 0 3
  · exact degree_pitch .gyemyeonjo 0 3
  · intro h
    simp only [readDegree, readPlace, h]
    decide +kernel

end Gugak

namespace Dong

structure Window where
  solo : ℕ
  upper : ℤ
  duration : ℤ
  lower : ℤ
  span : ℤ
  tone : ℤ
  tied : Bool

def relay : List Window → Prop
  | [] | [_] => True
  | a :: b :: rest => a.solo ≠ b.solo ∧ a.upper + a.duration = b.upper ∧
    a.lower + a.span = b.lower ∧ (b.tied = true ↔ a.tone = b.tone) ∧ relay (b :: rest)

def score (delay : ℤ) (xs : List Window) :=
  0 ≤ delay ∧ xs ≠ [] ∧ relay xs ∧ ∀ x ∈ xs,
    0 ≤ x.upper ∧ 0 ≤ x.lower ∧ 0 < x.duration ∧ 0 < x.span

def together (delay : ℤ) (xs : List Window) (e : Entries) :=
  score delay xs ∧ e.chorus - e.lead = delay ∧ e.chorus ≤ e.bass ∧ ∀ x ∈ xs,
    e.bass + x.lower ≤ e.lead + x.upper ∧
    e.lead + x.upper + x.duration ≤ e.bass + x.lower + x.span

def Window.earliest (x : Window) := x.upper + x.duration - (x.lower + x.span)
def Window.latest (x : Window) := x.upper - x.lower

def start (delay : ℤ) : List Window → ℤ
  | [] => delay
  | x :: xs => max x.earliest (start delay xs)

theorem start_le (delay t : ℤ) (xs : List Window) :
    start delay xs ≤ t ↔ delay ≤ t ∧ ∀ x ∈ xs, x.earliest ≤ t := by
  induction xs with
  | nil => simp [start]
  | cons x xs ih => simp [start, ih, and_left_comm]

theorem together_iff (delay : ℤ) (xs : List Window) (e : Entries) :
    together delay xs e ↔ score delay xs ∧ e.chorus - e.lead = delay ∧
      start delay xs ≤ e.bass - e.lead ∧ ∀ x ∈ xs, e.bass - e.lead ≤ x.latest := by
  simp only [together, start_le, Window.earliest, Window.latest]
  constructor
  · rintro ⟨hs, hd, hb, h⟩
    refine ⟨hs, hd, ⟨by omega, ?_⟩, ?_⟩ <;> intro x hx <;> have := h x hx <;> omega
  · rintro ⟨hs, hd, ⟨hb, hl⟩, hu⟩
    refine ⟨hs, hd, by omega, ?_⟩
    intro x hx
    have := hl x hx
    have := hu x hx
    omega

theorem relay_feasible (delay : ℤ) (xs : List Window) :
    (∃ e, together delay xs e) ↔ score delay xs ∧
      ∀ y ∈ xs, delay ≤ y.latest ∧ ∀ x ∈ xs, x.earliest ≤ y.latest := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨hs, _, hl, hu⟩ := (together_iff delay xs e).mp h
    exact ⟨hs, fun y hy ↦ (start_le delay y.latest xs).mp (hl.trans (hu y hy))⟩
  · rintro ⟨hs, h⟩
    refine ⟨⟨0,delay,start delay xs⟩, (together_iff _ _ _).mpr ?_⟩
    simp only [sub_zero]
    exact ⟨hs, trivial, le_rfl, fun y hy ↦ (start_le delay y.latest xs).mpr (h y hy)⟩

def first : Window := ⟨0,3,2,0,3,5,false⟩
def second (s : ℤ) : Window := ⟨1,5,2,3,s,5,true⟩
def third (b : ℤ) : Window := ⟨0,7,2,b,3,4,false⟩

theorem held_then_changed (e : Entries) :
    together 1 [first, second 2, third 5] e ↔
      e.chorus - e.lead = 1 ∧ e.bass - e.lead = 2 := by
  simp [together_iff, score, relay, start, Window.earliest, Window.latest, first, second, third]
  omega

theorem separate_pairs :
    (∃ e, together 1 [first, second 3] e) ∧ (∃ e, together 1 [second 3, third 6] e) ∧
    ¬ ∃ e, together 1 [first, second 3, third 6] e := by
  simp [relay_feasible, score, relay, Window.earliest, Window.latest, first, second, third]

end Dong

end Musiclib.Syntax.EastAsia
