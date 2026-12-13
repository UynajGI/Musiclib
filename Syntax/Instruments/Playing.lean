import Syntax.Instruments.Paths
import Syntax.Instruments.Keyboard
import Syntax.Instruments.Strings

namespace Musiclib.Syntax.Instruments
open Musiclib.Core

namespace Keyboard

def sustained (d : Pedal) (n : Note) (a : Fingering) : List (Hold × Duration) :=
  (holds n a).map fun h ↦ (h, d.release n)

def keys (k : Player) (d : Pedal) (stop : Note → Duration) :
    Machine Fingering (List (Hold × Duration)) :=
  Machine.blocks (fun n f ↦ Legal k n f ∧ d.release n = stop n) (sustained d)
    (fun x y ↦ Compatible k x.1 y.1)

theorem keys_iff (k : Player) (d : Pedal) (stop : Note → Duration) (s : Score)
    (p : Note → Fingering) : (keys k d stop).Plays p [] (notes s) ↔
      Playable k s p ∧ ∀ n ∈ notes s, d.release n = stop n := by
  have forget (ns : List Note) : ((ns.flatMap fun n ↦ sustained d n (p n)).map Prod.fst) =
      ns.flatMap fun n ↦ holds n (p n) := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]
      simp [sustained, Function.comp_def]
  have pairs := List.pairwise_map (f := (Prod.fst : Hold × Duration → Hold))
    (R := Compatible k) (l := (notes s).flatMap fun n ↦ sustained d n (p n))
  rw [forget] at pairs
  rw [keys, Machine.blocks_iff, ← pairs, Playable]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨⟨fun n hn ↦ (h n hn).1, hc⟩, fun n hn ↦ (h n hn).2⟩,
    fun ⟨⟨h, hc⟩, hr⟩ ↦ ⟨fun n hn ↦ ⟨h n hn, hr n hn⟩, hc⟩⟩

theorem pedal_path (k : Player) (d : Pedal) (stop : Note → Duration) (s : Score) :
    (∃ p, Playable k s p ∧ ∀ n ∈ notes s, d.release n = stop n) ↔
      (keys k d stop).Complete [] (notes s) (fun _ ↦ True) := by
  letI : Nonempty Fingering := ⟨⟨.right, 0, none⟩⟩
  rw [(keys k d stop).complete_iff (notes_nodup s)]
  simp only [keys_iff, and_true]

end Keyboard

namespace Strings
variable {count : ℕ}

namespace Guitar

def board (g : Setup count) : Machine (Stop count) (List (Note × Stop count)) :=
  Machine.blocks (Matches g) (fun n a ↦ [(n, a)])
    (fun x y ↦ Together g x.1 y.1 x.2 y.2)

theorem fret_path [NeZero count] (g : Setup count) (s : Score) :
    (∃ p, Playable g s p) ↔ (board g).Complete [] (notes s) (fun _ ↦ True) := by
  letI : Nonempty (Stop count) := ⟨⟨0, 0, none, 0⟩⟩
  rw [(board g).complete_iff (notes_nodup s)]
  simp only [board, Machine.single_iff, Playable, and_true]

end Guitar

namespace Bowed

def board (g : Setup count) : Machine (Stop count) (List (Note × Stop count)) :=
  Machine.blocks (Matches g) (fun n a ↦ [(n, a)])
    (fun x y ↦ Together g x.1 y.1 x.2 y.2)

theorem bow_path [NeZero count] (g : Setup count) (s : Score) :
    (∃ p, Playable g s p) ↔ (board g).Complete [] (notes s) (fun _ ↦ True) := by
  letI : Nonempty (Stop count) := ⟨⟨0, 0, 0, none, ⟨0, 0⟩⟩⟩
  rw [(board g).complete_iff (notes_nodup s)]
  simp only [board, Machine.single_iff, Playable, and_true]

end Bowed
end Strings

namespace Percussion
open Keyboard (Hand)

structure Player where
  reach : Hand → Band
  recovery : Hand → Duration

abbrev Strike (k : Player) (n : Note) (h : Hand) :=
  n.start < n.stop ∧ (k.reach h).contains n.pitch.chromatic

abbrev Separate (k : Player) (a b : Note) (i j : Hand) :=
  i = j → a.start + k.recovery i ≤ b.start ∨ b.start + k.recovery j ≤ a.start

def Playable (k : Player) (s : Score) (p : Note → Hand) :=
  (∀ n ∈ notes s, Strike k n (p n)) ∧
    (notes s).Pairwise fun a b ↦ Separate k a b (p a) (p b)

def hands (k : Player) : Machine Hand (List (Note × Hand)) :=
  Machine.blocks (Strike k) (fun n a ↦ [(n, a)])
    (fun x y ↦ Separate k x.1 y.1 x.2 y.2)

theorem hand_path (k : Player) (s : Score) :
    (∃ p, Playable k s p) ↔ (hands k).Complete [] (notes s) (fun _ ↦ True) := by
  letI : Nonempty Hand := ⟨.left⟩
  rw [(hands k).complete_iff (notes_nodup s)]
  simp only [hands, Machine.single_iff, Playable, and_true]

theorem alternating :
    let k : Player := ⟨fun _ ↦ ⟨60, 60⟩, fun _ ↦ 2⟩
    let n := Event.note ⟨.C, 0, 4⟩ 1
    let s : Score := ⟨[⟨[n, n, n]⟩]⟩
    Playable k s (fun a ↦ if a.index = 1 then .left else .right) ∧
      ¬ Playable k s (fun _ ↦ .right) := by
  dsimp only
  unfold Playable
  decide +kernel

end Percussion
end Musiclib.Syntax.Instruments
