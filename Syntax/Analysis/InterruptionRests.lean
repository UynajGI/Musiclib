import Syntax.Analysis.InterruptedLine
import Syntax.Alignment

namespace Musiclib.Syntax.Analysis.InterruptedLine
open Musiclib.Core Musiclib.Syntax.Schenker.SATB

private theorem scan_lookup {e : TimedEvent} {es : List Event} {n : ℕ} {t : Duration}
    (h : e ∈ timeline.scan n t es) : ∃ j, e.index = n + j ∧ es[j]? = some e.event := by
  induction es generalizing n t with
  | nil => simp [timeline.scan] at h
  | cons x xs ih =>
    rw [timeline.scan, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, rfl, rfl⟩
    obtain ⟨j, hj, he⟩ := ih h
    exact ⟨j + 1, by omega, he⟩

theorem original_event {s : Score} {i : Fin 4} {e : TimedEvent} (h : e ∈ line s i) :
    ∃ v, s.voices[i.val]? = some v ∧ v.events[e.index]? = some e.event := by
  unfold line timeline at h
  cases hv : s.voices[i.val]? with
  | none => simp [hv, timeline.scan] at h
  | some v =>
    rw [hv] at h
    obtain ⟨j, hj, he⟩ := scan_lookup h
    exact ⟨v, rfl, by simpa [hj] using he⟩

private abbrev Active (e : TimedEvent) (u : Duration) := e.start ≤ u ∧ u < e.stop

private theorem active_unique {es : List TimedEvent} {e f : TimedEvent} {u : Duration}
    (ordered : es.Pairwise (fun a b ↦ a.stop ≤ b.start ∧ a.index < b.index))
    (he : e ∈ es) (hf : f ∈ es) (a : Active e u) (b : Active f u) : e = f := by
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp he with rfl | hx <;> rcases List.mem_cons.mp hf with rfl | hy
    · rfl
    · exact False.elim (a.2.not_ge ((first _ hy).1.trans b.1))
    · exact False.elim (b.2.not_ge ((first _ hx).1.trans a.1))
    · exact ih tail hx hy

private theorem scan_covers {n : ℕ} {t u : Duration} {es : List Event} {last : TimedEvent}
    (start : t ≤ u) (hit : last ∈ timeline.scan n t es) (before : u < last.stop) :
    ∃ e ∈ timeline.scan n t es, Active e u := by
  induction es generalizing n t with
  | nil => simp [timeline.scan] at hit
  | cons x xs ih =>
    rw [timeline.scan] at hit ⊢
    by_cases h : u < t + x.duration
    · exact ⟨_, List.mem_cons_self, start, h⟩
    have next := (List.mem_cons.mp hit).resolve_left (fun eq ↦ h (by rwa [eq] at before))
    obtain ⟨e, he, a⟩ := ih (le_of_not_gt h) next
    exact ⟨e, List.mem_cons_of_mem _ he, a⟩

namespace IndexCertificate

variable {xs : List Frame} {k : Key} {s : Score} (c : IndexCertificate xs k)

abbrev frame (j : Fin 5) := readFrame xs (c.positions j)

abbrev Realized (s : Score) := Foreground s xs ∧ CompleteDeletion c

abbrev Deleted (s : Score) (i : Fin 4) (e : TimedEvent) :=
  e ∈ line s i ∧ e.pitch.isSome ∧ ∀ f ∈ deletionTarget c, (f.part i).index ≠ e.index

abbrev ActualRest (s : Score) (i : Fin 4) (e : TimedEvent) :=
  e ∈ line s i ∧ e.pitch = none ∧
  max (c.frame 1).stop e.start < min (c.frame 2).start e.stop

def Unbroken (s : Score) (i : Fin 4) :=
  ∀ u, (c.frame 1).stop ≤ u → u < (c.frame 2).start →
    ∃ e ∈ line s i, e.start ≤ u ∧ u < e.stop ∧ e.pitch.isSome

theorem frame_sync (fg : Foreground s xs) (j : Fin 5) : Sync s (c.frame j) :=
  fg.2.2.1 _ (List.get_mem xs (c.positions j))

theorem retained_sync (h : c.Realized s) : ∀ f ∈ deletionTarget c, Sync s f :=
  (Register.origin h.1 h.2).2

theorem window_order (fg : Foreground s xs) : (c.frame 1).stop ≤ (c.frame 2).start :=
  (List.pairwise_iff_get.mp fg.2.2.2.1) _ _ (c.ordered (by decide : (1 : Fin 5) < 2))

theorem note_readback (fg : Foreground s xs) (j : Fin 5) (i : Fin 4) :
    ∃ v d, s.voices[i.val]? = some v ∧
      v.events[((c.frame j).part i).index]? = some (.note ((c.frame j).part i).pitch d) := by
  obtain ⟨e, he, idx, pitch, _⟩ := (c.frame_sync fg j).2 i
  obtain ⟨v, hv, event⟩ := original_event he
  rw [idx] at event
  cases h : e.event with
  | rest => simp [TimedEvent.pitch, h] at pitch
  | note p d =>
    simp [TimedEvent.pitch, h] at pitch
    exact ⟨v, d, hv, by rwa [h, pitch] at event⟩

theorem deleted_source (fg : Foreground s xs) {i : Fin 4} {e : TimedEvent}
    (h : c.Deleted s i e) : (∃ f ∈ xs, (f.part i).index = e.index) ∧ ¬ c.ActualRest s i e := by
  refine ⟨fg.2.2.2.2 i e h.1 h.2.1, fun rest ↦ ?_⟩
  have somePitch := h.2.1
  simp [rest.2.1] at somePitch

theorem rest_readback {i : Fin 4} {e : TimedEvent} (h : c.ActualRest s i e) :
    ∃ v d, s.voices[i.val]? = some v ∧ v.events[e.index]? = some (.rest d) ∧ 0 < d := by
  obtain ⟨v, hv, event⟩ := original_event h.1
  have pos : e.start < e.stop :=
    (le_max_right ..).trans_lt (h.2.2.trans_le (min_le_right ..))
  cases eq : e.event with
  | note => have none := h.2.1; simp [TimedEvent.pitch, eq] at none
  | rest d =>
    refine ⟨v, d, hv, by rw [event, eq], ?_⟩
    simpa [TimedEvent.stop, eq, Event.duration] using pos

theorem unbroken_iff (fg : Foreground s xs) (i : Fin 4) :
    c.Unbroken s i ↔ ¬ ∃ e ∈ line s i, c.ActualRest s i e := by
  constructor
  · rintro all ⟨e, he, _, none, ov⟩
    obtain ⟨f, hf, hs, ht, pitch⟩ := all _ (le_max_left ..) (ov.trans_le (min_le_left ..))
    have eq := active_unique (Alignment.ordered _) he hf
      ⟨le_max_right .., ov.trans_le (min_le_right ..)⟩ ⟨hs, ht⟩
    simp [← eq, none] at pitch
  · intro no u left right
    obtain ⟨pos, sync⟩ := c.frame_sync fg 2
    obtain ⟨last, hit, _, _, _, stop⟩ := sync i
    obtain ⟨e, he, hs, ht⟩ := scan_covers zero_le hit ((right.trans pos).trans_le stop)
    refine ⟨e, he, hs, ht, ?_⟩
    cases h : e.pitch with
    | some => rfl
    | none => exact False.elim (no ⟨e, he, he, h, (max_le left hs).trans_lt (lt_min right ht)⟩)

end IndexCertificate

namespace RestExample

def pitch (j : Fin 5) (i : Fin 4) := ((Example.fiveCertificate.frame j).part i).pitch

def chord (pause : Bool) (j : Fin 5) : Frame :=
  let t := if j.val < 2 then j.val else j.val + 1
  ⟨t, t + 1, fun i ↦ ⟨if pause ∧ i = 0 then t else j.val, pitch j i⟩⟩

def frames (pause : Bool) : List Frame :=
  [chord pause 0, chord pause 1, chord pause 2, chord pause 3, chord pause 4]

def reading (pause : Bool) : IndexCertificate (frames pause) ⟨⟨.C, 0, 3⟩, .major⟩ where
  positions := fun j ↦ ⟨j.val, j.isLt⟩
  ordered := fun _ _ h ↦ h
  interruption := by cases pause <;> decide +kernel

def voice (pause : Bool) (i : Fin 4) : Voice :=
  let dominant := if pause ∧ i = 0 then [Event.note (pitch 1 i) 1, .rest 1]
    else [.note (pitch 1 i) 2]
  ⟨[.note (pitch 0 i) 1] ++ dominant ++
    [.note (pitch 2 i) 1, .note (pitch 3 i) 1, .note (pitch 4 i) 1]⟩

def score (pause : Bool) : Score :=
  ⟨[voice pause 0, voice pause 1, voice pause 2, voice pause 3]⟩

theorem same_structure (j : Fin 5) :
    ((reading false).frame j).start = ((reading true).frame j).start ∧
    ((reading false).frame j).stop = ((reading true).frame j).stop ∧
    ∀ i, (((reading false).frame j).part i).pitch = (((reading true).frame j).part i).pitch := by
  fin_cases j <;> exact ⟨rfl, rfl, fun _ ↦ rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem realized (pause : Bool) : (reading pause).Realized (score pause) := by
  refine ⟨?_, .single (.replace [] [] (.interrupt (reading pause).interruption))⟩
  cases pause <;> decide +kernel

theorem deleted_in_both (pause : Bool) :
    (reading pause).Deleted (score pause) 0 ⟨0, 0, .note ⟨.E, 0, 4⟩ 1⟩ := by
  cases pause <;> decide +kernel

set_option maxRecDepth 4096 in
theorem continuity_differs :
    (∀ i, (reading false).Unbroken (score false) i) ∧
    (reading true).ActualRest (score true) 0 ⟨2, 2, .rest 1⟩ ∧
    ¬ (reading true).Unbroken (score true) 0 ∧
    (∀ i, i ≠ 0 → (reading true).Unbroken (score true) i) := by
  have rest : (reading true).ActualRest (score true) 0 ⟨2, 2, .rest 1⟩ := by decide +kernel
  refine ⟨?_, rest, fun h ↦ ((reading true).unbroken_iff (realized true).1 0).mp h
    ⟨_, rest.1, rest⟩, ?_⟩
  · intro i
    apply ((reading false).unbroken_iff (realized false).1 i).mpr
    fin_cases i <;> decide +kernel
  · intro i hi
    apply ((reading true).unbroken_iff (realized true).1 i).mpr
    fin_cases i <;> first | exact False.elim (hi rfl) | decide +kernel

theorem stale_index_rejected : ¬ Sync (score true) ((reading false).frame 2) := by
  decide +kernel

end RestExample
end Musiclib.Syntax.Analysis.InterruptedLine
