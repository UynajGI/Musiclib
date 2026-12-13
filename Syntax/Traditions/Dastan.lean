import Syntax.Traditions.RoutesWest

namespace Musiclib.Syntax.Traditions.Dastan

open Musiclib.Syntax.Traditions.RoutesWest

structure Tune where
  label : ℕ
  beats : ℕ
  positive : 0 < beats
  deriving DecidableEq

inductive Selike where | large | small deriving DecidableEq

inductive Event where
  | selike (kind : Selike) (t : Tune)
  | tekit (t : Tune)
  | song (t : Tune)
  | mergul (t : Tune)
  deriving DecidableEq

abbrev Phrase := Tune × Tune

def encode (xs : List Phrase) : List Event :=
  xs.flatMap fun p ↦ [.song p.1, .mergul p.2]

def passage (s : Selike) (u v : Tune) (xs : List Phrase) : List Event :=
  .selike s u :: .tekit v :: encode xs

def vocal : Event → Option Tune
  | .song t => some t
  | _ => none

def instrumental : Event → Option Tune
  | .mergul t => some t
  | _ => none

theorem ordered (xs : List Phrase) :
    (encode xs).filterMap vocal = xs.map Prod.fst ∧
    (encode xs).filterMap instrumental = xs.map Prod.snd := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons p xs ih =>
    change (.song p.1 :: .mergul p.2 :: encode xs).filterMap vocal = _ ∧
      (.song p.1 :: .mergul p.2 :: encode xs).filterMap instrumental = _
    change p.1 :: (encode xs).filterMap vocal = p.1 :: xs.map Prod.fst ∧
      p.2 :: (encode xs).filterMap instrumental = p.2 :: xs.map Prod.snd
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem immediate (pre post : List Phrase) (p : Phrase) :
    encode (pre ++ p :: post) = encode pre ++ .song p.1 :: .mergul p.2 :: encode post := by
  simp [encode, List.flatMap_append]

theorem pieces (xs : List Phrase) : (encode xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (.song p.1 :: .mergul p.2 :: encode xs).length = _
    simp only [List.length_cons, ih]
    omega

def recover (ys : List Event) : List Phrase :=
  (ys.filterMap vocal).zip (ys.filterMap instrumental)

theorem recovered (xs : List Phrase) : recover (encode xs) = xs := by
  rw [recover, (ordered xs).1, (ordered xs).2]
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [ih]

def readPairs (ys : List Event) : Option (List Phrase) :=
  if encode (recover ys) = ys then some (recover ys) else none

theorem readPairs_iff (ys : List Event) (xs : List Phrase) :
    readPairs ys = some xs ↔ ys = encode xs := by
  constructor
  · intro h
    unfold readPairs at h
    split at h
    · rename_i he
      rw [← Option.some.inj h, he]
    · cases h
  · rintro rfl
    simp [readPairs, recovered]

def sizeOK (xs : List Phrase) := 3 ≤ xs.length ∧ xs.length ≤ 6

def parse : List Event → Option (Selike × Tune × Tune × List Phrase)
  | .selike s u :: .tekit v :: ys => do
    let xs ← readPairs ys
    if 3 ≤ xs.length ∧ xs.length ≤ 6 then some (s,u,v,xs) else none
  | _ => none

theorem parse_iff (ys : List Event) (s : Selike) (u v : Tune) (xs : List Phrase) :
    parse ys = some (s,u,v,xs) ↔ ys = passage s u v xs ∧ sizeOK xs := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i a b c zs
      cases he : readPairs zs with
      | none => simp [he] at h
      | some ps =>
        have eq := (readPairs_iff zs ps).mp he
        rw [he] at h
        change (if 3 ≤ ps.length ∧ ps.length ≤ 6 then some (a,b,c,ps) else none) = _ at h
        split at h
        · rename_i ok
          cases h
          exact ⟨by rw [eq]; rfl, ok⟩
        · cases h
    · cases h
  · rintro ⟨rfl, ok⟩
    have h := (readPairs_iff (encode xs) xs).mpr rfl
    simp [passage, parse, h, sizeOK] at ok ⊢
    exact ok

theorem terminal (xs : List Phrase) (s : Selike) (u v t : Tune) :
    (passage s u v xs).getLast? = some (.mergul t) ↔
      ∃ a, xs.getLast? = some (a,t) := by
  induction xs with
  | nil => simp [passage, encode]
  | cons p xs ih =>
    cases xs with
    | nil => cases p; simp [passage, encode]
    | cons q qs =>
      simpa [passage, encode, List.getLast?_cons] using ih

theorem accepted_last (ys : List Event) (s : Selike) (u v : Tune) (xs : List Phrase)
    (h : parse ys = some (s,u,v,xs)) :
    ∃ a t, xs.getLast? = some (a,t) ∧ ys.getLast? = some (.mergul t) := by
  obtain ⟨rfl, hlo, _⟩ := (parse_iff ys s u v xs).mp h
  have hn : xs ≠ [] := by intro e; simp [e] at hlo
  obtain ⟨a,t,he⟩ : ∃ a t, xs.getLast? = some (a,t) :=
    ⟨(xs.getLast hn).1, (xs.getLast hn).2, List.getLast?_eq_getLast_of_ne_nil hn⟩
  exact ⟨a,t,he,(terminal xs s u v t).mpr ⟨a,he⟩⟩

def beats : Event → ℕ
  | .selike _ t | .tekit t | .song t | .mergul t => t.beats

def elapsed (ys : List Event) := (ys.map beats).sum

theorem elapsed_append (ys zs : List Event) :
    elapsed (ys ++ zs) = elapsed ys + elapsed zs := by simp [elapsed]

theorem duration (xs : List Phrase) :
    elapsed (encode xs) = (xs.map fun p ↦ p.1.beats + p.2.beats).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change elapsed ([.song p.1, .mergul p.2] ++ encode xs) = _
    rw [elapsed_append, ih]
    simp [elapsed, beats]

def begins (ys : List Event) (e : Event) (t : ℕ) :=
  ∃ pre post, ys = pre ++ e :: post ∧ elapsed pre = t

theorem begins_cons (x e : Event) (ys : List Event) (t : ℕ) :
    begins (x :: ys) e t ↔ (x = e ∧ t = 0) ∨ ∃ k, begins ys e k ∧ t = beats x + k := by
  constructor
  · rintro ⟨_ | ⟨y,pre⟩,post,h,rfl⟩
    · exact Or.inl ⟨(List.cons.inj h).1,rfl⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj h
      exact Or.inr ⟨elapsed pre,⟨pre,post,rfl,rfl⟩,by simp [elapsed]⟩
  · rintro (⟨rfl,rfl⟩ | ⟨_,⟨pre,post,rfl,rfl⟩,rfl⟩)
    · exact ⟨[],ys,rfl,rfl⟩
    · exact ⟨x :: pre,post,rfl,by simp [elapsed]⟩

theorem pair_boundaries (xs : List Phrase) (t : ℕ) (a : Tune) :
    (begins (encode xs) (.song a) t ↔
      ∃ pre b post, xs = pre ++ (a,b) :: post ∧ t = elapsed (encode pre)) ∧
    (begins (encode xs) (.mergul a) t ↔
      ∃ pre b post, xs = pre ++ (b,a) :: post ∧ t = elapsed (encode pre) + b.beats) := by
  induction xs generalizing t with
  | nil => simp [encode, begins]
  | cons p xs ih =>
    change (begins (.song p.1 :: .mergul p.2 :: encode xs) (.song a) t ↔ _) ∧
      (begins (.song p.1 :: .mergul p.2 :: encode xs) (.mergul a) t ↔ _)
    constructor
    · simp only [begins_cons, Event.song.injEq, reduceCtorEq, false_and, false_or, beats]
      constructor
      · rintro (⟨rfl,rfl⟩ | ⟨_,⟨k,hk,rfl⟩,rfl⟩)
        · exact ⟨[],p.2,xs,rfl,rfl⟩
        · obtain ⟨pre,b,post,rfl,rfl⟩ := (ih k).1.mp hk
          exact ⟨p :: pre,b,post,rfl,by simp [duration,add_assoc]⟩
      · rintro ⟨_ | ⟨q,pre⟩,b,post,h,rfl⟩
        · obtain ⟨rfl,rfl⟩ := List.cons.inj h
          exact Or.inl ⟨rfl,rfl⟩
        · obtain ⟨rfl,rfl⟩ := List.cons.inj h
          exact Or.inr ⟨p.2.beats + elapsed (encode pre),
            ⟨elapsed (encode pre), (ih _).1.mpr ⟨pre,b,post,rfl,rfl⟩,rfl⟩,
            by simp [duration,add_assoc]⟩
    · simp only [begins_cons, Event.mergul.injEq, reduceCtorEq, false_and, false_or, beats]
      constructor
      · rintro ⟨_,(⟨rfl,rfl⟩ | ⟨k,hk,rfl⟩),rfl⟩
        · exact ⟨[],p.1,xs,rfl,by simp [elapsed,encode]⟩
        · obtain ⟨pre,b,post,rfl,rfl⟩ := (ih k).2.mp hk
          exact ⟨p :: pre,b,post,rfl,by simp [duration,add_assoc]⟩
      · rintro ⟨_ | ⟨q,pre⟩,b,post,h,rfl⟩
        · obtain ⟨rfl,rfl⟩ := List.cons.inj h
          exact ⟨0, Or.inl ⟨rfl,rfl⟩, by simp [elapsed,encode]⟩
        · obtain ⟨rfl,rfl⟩ := List.cons.inj h
          exact ⟨p.2.beats + (elapsed (encode pre) + b.beats),
            Or.inr ⟨elapsed (encode pre) + b.beats, (ih _).2.mpr ⟨pre,b,post,rfl,rfl⟩,rfl⟩,
            by simp [duration,add_assoc]⟩

theorem beats_pos (e : Event) : 0 < beats e := by
  cases e with
  | selike _ t | tekit t | song t | mergul t => exact t.positive

theorem unique_onset (ys : List Event) (t : ℕ) (x y : Event)
    (hx : begins ys x t) (hy : begins ys y t) : x = y := by
  induction ys generalizing t with
  | nil => simp [begins] at hx
  | cons z zs ih =>
    have hp := beats_pos z
    rw [begins_cons] at hx hy
    rcases hx with ⟨rfl, h⟩ | ⟨i, hi, h⟩ <;> rcases hy with ⟨rfl, g⟩ | ⟨j, hj, g⟩
    · rfl
    · omega
    · omega
    · exact ih i hi (by rwa [show i = j by omega])

theorem transition (s : Selike) (u v : Tune) (p : Phrase) (xs : List Phrase) (x : Event) :
    (begins (passage s u v (p :: xs)) x u.beats ↔ x = .tekit v) ∧
    (begins (passage s u v (p :: xs)) x (u.beats + v.beats) ↔ x = .song p.1) := by
  have ht : begins (passage s u v (p :: xs)) (.tekit v) u.beats :=
    ⟨[.selike s u],encode (p :: xs),rfl,by simp [elapsed, beats]⟩
  have ha : begins (passage s u v (p :: xs)) (.song p.1) (u.beats + v.beats) :=
    ⟨[.selike s u,.tekit v],.mergul p.2 :: encode xs,rfl,by simp [elapsed, beats]⟩
  exact ⟨⟨fun h ↦ unique_onset _ _ _ _ h ht, by rintro rfl; exact ht⟩,
    ⟨fun h ↦ unique_onset _ _ _ _ h ha, by rintro rfl; exact ha⟩⟩

def aligned (n : ℕ) (ys : List Event) :=
  ∀ pre post, ys = pre ++ post → n ∣ elapsed pre

theorem aligned_iff (n : ℕ) (ys : List Event) :
    aligned n ys ↔ ∀ e ∈ ys, n ∣ beats e := by
  induction ys with
  | nil => simp [aligned, elapsed]
  | cons x ys ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · intro h
      have hx : n ∣ beats x := by simpa [elapsed] using h [x] ys rfl
      refine ⟨hx, ?_⟩
      rintro pre post rfl
      have hh : n ∣ beats x + elapsed pre := by
        simpa [elapsed] using h (x :: pre) post rfl
      exact (Nat.dvd_add_right hx).mp hh
    · rintro ⟨hx,h⟩ (_ | ⟨y,pre⟩) post he
      · exact dvd_zero n
      · obtain ⟨rfl,rfl⟩ := List.cons.inj he
        simpa [elapsed] using dvd_add hx (h pre post rfl)

theorem pair_alignment (n : ℕ) (xs : List Phrase) :
    aligned n (encode xs) ↔ ∀ p ∈ xs, n ∣ p.1.beats ∧ n ∣ p.2.beats := by
  rw [aligned_iff]
  induction xs with
  | nil => simp [encode]
  | cons p xs ih =>
    change (∀ e ∈ (.song p.1 :: .mergul p.2 :: encode xs), n ∣ beats e) ↔ _
    simp only [List.forall_mem_cons, ih, and_assoc]
    rfl

def barCount (n : ℕ) (ys : List Event) := (ys.map fun x ↦ beats x / n).sum

theorem total_not_enough :
    let p : Phrase := (⟨0,1,by decide⟩,⟨1,3,by decide⟩)
    2 ∣ elapsed (encode [p,p,p]) ∧ ¬ aligned 2 (encode [p,p,p]) := by
  dsimp only
  rw [pair_alignment, duration]
  simp

theorem bars (n : ℕ) (hn : 0 < n) (ys : List Event) (h : aligned n ys) :
    elapsed ys = n * barCount n ys ∧ barCount n ys = elapsed ys / n := by
  have total : elapsed ys = n * barCount n ys := by
    rw [aligned_iff] at h
    induction ys with
    | nil => simp [elapsed, barCount]
    | cons x ys ih =>
      rw [List.forall_mem_cons] at h
      change beats x + elapsed ys = n * (beats x / n + barCount n ys)
      rw [ih h.2, Nat.mul_add, Nat.mul_comm n (beats x / n), Nat.div_mul_cancel h.1]
  exact ⟨total, by rw [total, Nat.mul_div_cancel_left _ hn]⟩

theorem ussak (s : Selike) (u v : Tune) (a b c : Phrase) :
    parse (passage s u v [a,b,c]) = some (s,u,v,[a,b,c]) ∧
    (encode [a,b,c]).filterMap vocal = [a.1,b.1,c.1] ∧
    (encode [a,b,c]).filterMap instrumental = [a.2,b.2,c.2] ∧
    (encode [a,b,c]).length = 6 ∧
    (passage s u v [a,b,c]).getLast? = some (.mergul c.2) := by
  rw [parse_iff, (ordered _).1, (ordered _).2, pieces, terminal]
  exact ⟨⟨rfl, by simp [sizeOK]⟩,rfl,rfl,rfl,c.1,rfl⟩

theorem counts_example (n : ℕ) (hn : 0 < n) :
    ∃ xs : List Phrase, xs.length = 3 ∧ (encode xs).length = 6 ∧
      aligned n (encode xs) ∧ barCount n (encode xs) = 9 := by
  let p : Phrase := (⟨0,n,hn⟩,⟨1,n+n,by omega⟩)
  let xs := [p,p,p]
  have ha : aligned n (encode xs) := by
    rw [pair_alignment]
    simp [xs, p, dvd_add (dvd_refl n) (dvd_refl n)]
  have ht : elapsed (encode xs) = n * 9 := by
    rw [duration]
    simp [xs, p]
    omega
  exact ⟨xs,rfl,rfl,ha,by rw [(bars n hn _ ha).2, ht, Nat.mul_div_cancel_left _ hn]⟩

theorem missing_tekit (s : Selike) (u : Tune) (p : Phrase) (xs : List Phrase) :
    parse (.selike s u :: encode (p :: xs)) = none := rfl

def alternates : List Refrain → Bool
  | [] => true
  | .xona :: .bozguy :: ys => alternates ys
  | _ => false

def roles : Event → Option Refrain
  | .song _ => some .xona
  | .mergul _ => some .bozguy
  | _ => none

theorem alternation (xs : List Phrase) : alternates ((encode xs).filterMap roles) = true := by
  induction xs with
  | nil => rfl
  | cons p xs ih => exact ih

theorem return_iff (extra bars : ℕ) :
    alternates ((returnGroup extra bars).map Prod.fst) = true ↔ extra = 0 := by
  cases extra with
  | zero => simp [returnGroup, alternates]
  | succ k => simp [returnGroup, List.replicate_succ, alternates]

theorem same_count (a b c : Phrase) (n : ℕ) :
    (encode [a,b,c]).length = (returnGroup 4 n).length ∧
    alternates ((encode [a,b,c]).filterMap roles) = true ∧
    alternates ((returnGroup 4 n).map Prod.fst) = false :=
  ⟨rfl, alternation _, rfl⟩

end Musiclib.Syntax.Traditions.Dastan
