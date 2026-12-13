import Syntax.Instruments.Paths
import Syntax.Instruments.Air

namespace Musiclib.Syntax.Instruments.Breath
open Musiclib.Core

variable {A : Type}

def usage (rate : A → Duration) (fill : A → Bool) (p : Note → A) : AirPlan :=
  ⟨fun n ↦ rate (p n), fun n ↦ fill (p n)⟩

def breathing (l : Lungs) (rate : A → Duration) (fill : A → Bool) (test : Note → A → Prop) :
    Machine A (Duration × ℚ) where
  valid n s a := test n a ∧ Ready l (usage rate fill (fun _ ↦ a)) s.1 s.2 n
  advance n s a :=
    let p := usage rate fill (fun _ ↦ a)
    (n.stop, supply l p s.2 n - cost p n)

theorem breathing_iff (l : Lungs) (rate : A → Duration) (fill : A → Bool)
    (test : Note → A → Prop) (p : Note → A) (last : Duration) (r : ℚ) (ns : List Note) :
    (breathing l rate fill test).Plays p (last, r) ns ↔
      (∀ n ∈ ns, test n (p n)) ∧ run l (usage rate fill p) last r ns = true := by
  induction ns generalizing last r with
  | nil => simp [Machine.Plays, run]
  | cons n ns ih =>
    let q := usage rate fill p
    rw [Machine.Plays, step, List.forall_mem_cons]
    change (test n (p n) ∧ Ready l q last r n) ∧
      (breathing l rate fill test).Plays p (n.stop, supply l q r n - cost q n) ns ↔ _
    rw [ih]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ ↦ ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ ↦ ⟨⟨a, b⟩, c, d⟩⟩

namespace Wind

def route (k : Player) : Machine Attack (Duration × ℚ) :=
  breathing k.lungs (fun a ↦ a.register.rate) Attack.refill (InRegister k)

theorem wind_path (k : Player) (v : Voice) :
    (∃ p, Playable k v p) ↔
      (route k).Complete (0, k.lungs.capacity) (line 0 v) (fun _ ↦ k.instrument.inRange v) := by
  letI : Nonempty Attack := ⟨⟨⟨⟨0, 0⟩, ⟨0, 0⟩, 1⟩, 0, false⟩⟩
  rw [(route k).complete_iff (line_nodup 0 v)]
  apply exists_congr
  intro p
  rw [route, breathing_iff]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

end Wind

namespace Singing

def bridge (k : Singer) : Machine Attack (Option (Note × Mechanism)) where
  valid n prev a := match prev with
    | none => True
    | some (b, m) => b.stop = n.start → m ≠ a.mechanism →
      k.passaggio.contains b.pitch.chromatic ∨ k.passaggio.contains n.pitch.chromatic
  advance n _ a := some (n, a.mechanism)

theorem bridge_iff (k : Singer) (p : Note → Attack) (ns : List Note) :
    (bridge k).Plays p none ns ↔ ∀ z ∈ ns.zip ns.tail, Connects k p z.1 z.2 := by
  have tail (xs : List Note) (n : Note) :
      (bridge k).Plays p (some (n, (p n).mechanism)) xs ↔
        ∀ z ∈ (n :: xs).zip xs, Connects k p z.1 z.2 := by
    induction xs generalizing n with
    | nil => simp [Machine.Plays]
    | cons a xs ih =>
      rw [Machine.Plays, List.zip_cons_cons, List.forall_mem_cons]
      exact and_congr Iff.rfl (ih a)
  cases ns with
  | nil => simp [Machine.Plays]
  | cons n ns =>
    rw [Machine.Plays]
    exact ⟨fun h ↦ (tail ns n).mp h.2, fun h ↦ ⟨trivial, (tail ns n).mpr h⟩⟩

def route (k : Singer) :=
  (breathing k.lungs (fun a : Attack ↦ k.rate a.mechanism) Attack.refill
    (fun n a ↦ (k.pitches a.mechanism).contains n.pitch.chromatic)).both (bridge k)

def start (k : Singer) : (Duration × ℚ) × Option (Note × Mechanism) :=
  ((0, k.lungs.capacity), none)

theorem route_iff (k : Singer) (p : Note → Attack) (v : Voice) :
    (route k).Plays p (start k) (line 0 v) ↔
      Feasible k.lungs (air k p) v ∧
      (∀ n ∈ line 0 v, (k.pitches (p n).mechanism).contains n.pitch.chromatic) ∧
      ∀ z ∈ (line 0 v).zip (line 0 v).tail, Connects k p z.1 z.2 := by
  rw [route, start, Machine.both_iff, breathing_iff, bridge_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨b, a, c⟩, fun ⟨b, a, c⟩ ↦ ⟨⟨a, b⟩, c⟩⟩

def phrasing (v : Voice) (lyrics : List Syllable) (weight : Duration → ℕ) (out : List Attack) :=
  ∃ p, (line 0 v).map p = out ∧ Prosody v lyrics weight p

theorem vocal_path (k : Singer) (v : Voice) (lyrics : List Syllable) (weight : Duration → ℕ) :
    (∃ p, Singable k v lyrics weight p) ↔
      (route k).Complete (start k) (line 0 v) (phrasing v lyrics weight) := by
  letI : Nonempty Attack := ⟨⟨.lower, 0, false⟩⟩
  rw [(route k).complete_iff (line_nodup 0 v)]
  constructor
  · rintro ⟨p, ha, hb, hc, hd⟩
    exact ⟨p, (route_iff k p v).mpr ⟨ha, hb, hc⟩, p, rfl, hd⟩
  · rintro ⟨p, hp, q, he, hq⟩
    obtain ⟨ha, hb, hc⟩ := (route_iff k q v).mp (((route k).plays_congr he _).mpr hp)
    exact ⟨q, ha, hb, hc, hq⟩

end Singing
end Musiclib.Syntax.Instruments.Breath
