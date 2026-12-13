import Syntax.Traditions.Dastan

namespace Musiclib.Syntax.Traditions.Segah

open Dastan (Tune)
open RoutesWest (Refrain)

inductive Role where
  | saraxbori | tarona | suporish | talqini | nasri | ufari
  deriving DecidableEq

abbrev Item := Role × Tune

structure Passage where
  saraxbori : Tune
  tarona : Fin 7 → Tune
  talqini : Tune
  nasri : Tune
  ufari : Tune

def render (p : Passage) : List Item :=
  [(.saraxbori, p.saraxbori), (.tarona, p.tarona 0), (.tarona, p.tarona 1),
   (.tarona, p.tarona 2), (.tarona, p.tarona 3), (.tarona, p.tarona 4),
   (.tarona, p.tarona 5), (.suporish, p.tarona 6), (.talqini, p.talqini),
   (.nasri, p.nasri), (.ufari, p.ufari)]

def readTarona : Item → Option Tune
  | (.tarona, x) | (.suporish, x) => some x
  | _ => none

theorem ordered (p : Passage) :
    (render p).length = 11 ∧ (render p).filterMap readTarona = List.ofFn p.tarona ∧
    (render p).drop 7 = [(.suporish, p.tarona 6), (.talqini, p.talqini),
      (.nasri, p.nasri), (.ufari, p.ufari)] := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

def parse : List Item → Option Passage
  | [(.saraxbori, s), (.tarona, a), (.tarona, b), (.tarona, c), (.tarona, d),
     (.tarona, e), (.tarona, f), (.suporish, g), (.talqini, t), (.nasri, n), (.ufari, u)] =>
    some ⟨s, ![a,b,c,d,e,f,g], t, n, u⟩
  | _ => none

theorem parse_iff (ys : List Item) (p : Passage) : parse ys = some p ↔ ys = render p := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl
    have h : ![p.tarona 0,p.tarona 1,p.tarona 2,p.tarona 3,p.tarona 4,
        p.tarona 5,p.tarona 6] = p.tarona := by
      funext i
      fin_cases i <;> rfl
    change some (Passage.mk p.saraxbori _ p.talqini p.nasri p.ufari) = _
    rw [h]

def elapsed (ys : List Item) := (ys.map fun x ↦ x.2.beats).sum

def starts (ys : List Item) (i : ℕ) (x : Item) (t : ℕ) : Prop :=
  ∃ pre post, ys = pre ++ x :: post ∧ pre.length = i ∧ elapsed pre = t

theorem starts_iff (ys : List Item) (i : ℕ) (x : Item) (t : ℕ) :
    starts ys i x t ↔ ys[i]? = some x ∧ t = elapsed (ys.take i) := by
  constructor
  · rintro ⟨pre, post, rfl, rfl, rfl⟩
    simp
  · rintro ⟨hx, rfl⟩
    induction ys generalizing i with
    | nil => simp at hx
    | cons y ys ih =>
      cases i with
      | zero =>
        have h : y = x := Option.some.inj hx
        exact ⟨[],ys,by rw [h]; rfl,rfl,rfl⟩
      | succ i =>
        obtain ⟨pre,post,he,hk,ht⟩ := ih i hx
        exact ⟨y :: pre,post,by rw [he]; rfl,congrArg Nat.succ hk,
          congrArg (fun n ↦ y.2.beats + n) ht⟩

theorem unique_onset (ys : List Item) (i j : ℕ) (a b : Item) (t : ℕ)
    (ha : starts ys i a t) (hb : starts ys j b t) : i = j ∧ a = b := by
  obtain ⟨pre,post,h,rfl,rfl⟩ := ha
  obtain ⟨left,right,g,rfl,ht⟩ := hb
  rw [h] at g
  clear h
  induction pre generalizing left with
  | nil =>
    cases left with
    | nil => exact ⟨rfl, (List.cons.inj g).1⟩
    | cons l ls =>
      have hp := l.2.positive
      change l.2.beats + elapsed ls = 0 at ht
      omega
  | cons x xs ih =>
    cases left with
    | nil =>
      have hp := x.2.positive
      change 0 = x.2.beats + elapsed xs at ht
      omega
    | cons l ls =>
      obtain ⟨rfl, htail⟩ := List.cons.inj g
      change x.2.beats + elapsed ls = x.2.beats + elapsed xs at ht
      obtain ⟨h1, h2⟩ := ih ls htail (Nat.add_left_cancel ht)
      exact ⟨congrArg Nat.succ h1,h2⟩

def prior (p : Passage) (k : ℕ) :=
  p.saraxbori.beats + (((List.ofFn p.tarona).take k).map Tune.beats).sum

def mark (i : Fin 7) : Role := if i = 6 then .suporish else .tarona

theorem tarona_iff (p : Passage) (i : Fin 7) (x : Item) (t : ℕ) :
    starts (render p) (i.val + 1) x t ↔ x = (mark i, p.tarona i) ∧ t = prior p i.val := by
  rw [starts_iff]
  fin_cases i <;> simp [render, mark, prior, elapsed, List.ofFn_succ, eq_comm]

theorem boundaries (p : Passage) (x : Item) (t : ℕ) :
    (starts (render p) 0 x t ↔ x = (.saraxbori,p.saraxbori) ∧ t = 0) ∧
    (starts (render p) 8 x t ↔ x = (.talqini,p.talqini) ∧ t = prior p 7) ∧
    (starts (render p) 9 x t ↔ x = (.nasri,p.nasri) ∧ t = prior p 7 + p.talqini.beats) ∧
    (starts (render p) 10 x t ↔ x = (.ufari,p.ufari) ∧
      t = prior p 7 + p.talqini.beats + p.nasri.beats) := by
  simp [starts_iff, render, prior, elapsed, List.ofFn_succ, add_assoc, eq_comm]

theorem handover (p : Passage) : prior p 7 = prior p 6 + (p.tarona 6).beats := by
  simp [prior, List.ofFn_succ, add_assoc]

theorem bridge_iff (p : Passage) (x y : Item) (t : ℕ) :
    (starts (render p) 7 x t ∧ starts (render p) 8 y (t + x.2.beats)) ↔
      x = (.suporish,p.tarona 6) ∧ y = (.talqini,p.talqini) ∧ t = prior p 6 := by
  have hs : starts (render p) 7 x t ↔ x = (.suporish,p.tarona 6) ∧ t = prior p 6 :=
    tarona_iff p 6 x t
  rw [hs, (boundaries p y _).2.1, handover]
  constructor
  · exact fun h ↦ ⟨h.1.1,h.2.1,h.1.2⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

def total (p : Passage) := prior p 7 + p.talqini.beats + p.nasri.beats + p.ufari.beats

theorem duration (p : Passage) : elapsed (render p) = total p := by
  simp [elapsed, render, total, prior, List.ofFn_succ, add_assoc]

def finish (ys : List Item) : Option (Tune × ℕ) := do
  let _ ← parse ys
  let last ← ys.getLast?
  return (last.2, elapsed ys)

theorem finish_iff (ys : List Item) (u : Tune) (t : ℕ) :
    finish ys = some (u,t) ↔ ∃ p, ys = render p ∧ u = p.ufari ∧ t = total p := by
  constructor
  · intro h
    cases hp : parse ys with
    | none => simp [finish,hp] at h
    | some p =>
      obtain rfl := (parse_iff ys p).mp hp
      rw [finish, hp, duration] at h
      change some (p.ufari, total p) = some (u,t) at h
      exact ⟨p,rfl,(congrArg Prod.fst (Option.some.inj h)).symm,
        (congrArg Prod.snd (Option.some.inj h)).symm⟩
  · rintro ⟨p,rfl,rfl,rfl⟩
    rw [finish, (parse_iff _ p).mpr rfl, duration]
    rfl

theorem rejected (p : Passage) (x : Item) (xs : List Item) :
    finish ((render p).take 7 ++ (render p).drop 8) = none ∧
    finish (render p ++ x :: xs) = none := ⟨rfl,rfl⟩

theorem first_barline (p : Passage) (t : ℕ) :
    (starts (render p) 1 (.tarona,p.tarona 0) t ∧ 2 ∣ t) ↔
      t = p.saraxbori.beats ∧ 2 ∣ p.saraxbori.beats := by
  simp [starts_iff,render,elapsed]
  rintro rfl
  rfl

theorem no_double (pre post : List Refrain) :
    Dastan.alternates (pre ++ .xona :: .xona :: post) = false := by
  induction pre using List.twoStepInduction with
  | nil => rfl
  | singleton x => cases x <;> rfl
  | cons_cons x y xs ih => cases x <;> cases y <;> first | rfl | exact ih

theorem incompatible (p : Passage) (r : Role → Refrain)
    (ht : r .talqini = .xona) (hn : r .nasri = .xona)
    (xs : List Dastan.Phrase) (pre post : List Refrain) :
    (Dastan.encode xs).filterMap Dastan.roles ≠
      pre ++ (((render p).drop 8).take 2).map (fun x ↦ r x.1) ++ post := by
  intro h
  have ha := Dastan.alternation xs
  rw [h, List.append_assoc] at ha
  change Dastan.alternates (pre ++ r .talqini :: r .nasri :: post) = true at ha
  rw [ht, hn, no_double] at ha
  cases ha

def tag : Role → Refrain
  | .tarona | .suporish => .bozguy
  | _ => .xona

def regroup (p : Passage) : List Dastan.Phrase :=
  [(p.tarona 4,p.tarona 5), (p.tarona 6,p.talqini), (p.nasri,p.ufari)]

theorem equal_counts (p : Passage) :
    let ys := (render p).drop 5
    let zs := Dastan.encode (regroup p)
    let a := ys.map fun x ↦ tag x.1
    let b := zs.filterMap Dastan.roles
    Dastan.sizeOK (regroup p) ∧ ys.map Prod.snd = (regroup p).flatMap (fun q ↦ [q.1,q.2]) ∧
    ys.length = zs.length ∧ elapsed ys = Dastan.elapsed zs ∧
    (∀ k, a.count k = b.count k) ∧ a ≠ b := by
  refine ⟨by simp [Dastan.sizeOK,regroup],rfl,rfl,rfl,?_,?_⟩
  · intro k; cases k <;> rfl
  · intro h
    have hc := congrArg List.head? h
    change some Refrain.bozguy = some Refrain.xona at hc
    cases hc

end Musiclib.Syntax.Traditions.Segah
