import Math.Global.Chinese

namespace Musiclib.Global.Chinese
open Musiclib.Core

def twelve (i : Fin 12) := jingfang (Fin.castLE (by decide) i)

theorem twelve_step (i : Fin 12) : (twelve i).val = (pipe i.val).val⁻¹ := rfl

theorem root_octave : semitone ^ 12 = 2 := by
  unfold semitone
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

theorem fifths_open (k : ℤ) : (pipe 12).val⁻¹ / (pipe 0).val⁻¹ ≠ 2 ^ k :=
  fun h ↦ (by decide : (12 : ℕ) ≠ 0) ((octave_ratio 12 0 k).mp h).1

theorem truncation {q r ε : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) (he : r - q ≤ ε) (n : ℕ) :
    0 ≤ r ^ (n+1) - q ^ (n+1) ∧ r ^ (n+1) - q ^ (n+1) ≤ (n+1 : ℝ) * ε * r ^ n := by
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hq hr _), ?_⟩
  induction n with
  | zero => simpa using he
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih (hq.trans hr)
    have g := mul_le_mul he (pow_le_pow_left₀ hq hr (n+1)) (pow_nonneg hq _)
      ((sub_nonneg.mpr hr).trans he)
    push_cast
    simp only [pow_succ] at h g ⊢
    linarith only [h, g]

theorem historical_gap : 6681 / 10^27 ≤ 2 - zhu25 ^ 12 ∧ 2 - zhu25 ^ 12 < 6682 / 10^27 := by
  norm_num [zhu25]

noncomputable def centValue (x : ℝ) := 1200 * Real.log x / Real.log 2

theorem cent_drift (x y : ℝ) (n : ℕ) :
    centValue (x ^ n) - centValue (y ^ n) = n * (centValue x - centValue y) := by
  simp only [centValue, Real.log_pow]
  ring

abbrev Lu := PitchClass12

def ya : Fin 7 → Lu := ![0,2,4,6,7,9,11]
def yan : Fin 7 → Lu := ![0,2,4,5,7,9,10]

def functionName (x : Lu) : String :=
  !["宫","","商","","角","清角","变徵","徵","","羽","闰","变宫"] (⟨x.val, x.val_lt⟩ : Fin 12)

variable {n : ℕ}

def collection (a : Fin n → Lu) (g : Lu) := Finset.univ.image fun i ↦ g + a i

def tonic (a : Fin n → Lu) (m : Mode n) := m.1 + a m.2

theorem change_mode (a : Fin n → Lu) (ha : Function.Injective a) (g : Lu) (i j : Fin n) :
    tonic a (g,i) ≠ tonic a (g,j) ↔ i ≠ j := by simp [tonic, ha.eq_iff]

theorem shift_roles (a : Fin n → Lu) (m : Mode n) (t x : Lu) :
    tonic a (rotate t m) = t + tonic a m ∧
    (t + x ∈ collection a (rotate t m).1 ↔ x ∈ collection a m.1) ∧
    functionName (t + x - (rotate t m).1) = functionName (x - m.1) := by
  simp [tonic, collection, rotate, add_assoc]

theorem orbit_iff (m p : Mode n) : (∃ t, rotate t m = p) ↔ m.2 = p.2 := by
  constructor
  · rintro ⟨t,rfl⟩; rfl
  · intro h
    exact ⟨p.1 - m.1, Prod.ext (sub_add_cancel _ _) h⟩

theorem representatives (n : ℕ) :
    Fintype.card (Fin n) = n ∧ ∀ m : Mode n, ∃! i : Fin n, ∃ t, rotate t m = (0,i) := by
  refine ⟨Fintype.card_fin _, fun m ↦ ⟨m.2, (orbit_iff _ _).mpr rfl, ?_⟩⟩
  exact fun i h ↦ ((orbit_iff m (0,i)).mp h).symm

set_option maxHeartbeats 2000000 in
theorem tables : collection ya 5 = collection heptatonic 0 ∧
    collection yan 7 = collection heptatonic 0 ∧ collection ya 0 ≠ collection yan 0 ∧
    collection ya 0 ≠ collection heptatonic 0 ∧ collection yan 0 ≠ collection heptatonic 0 ∧
    tonic pentatonic (0,0) ≠ tonic pentatonic (0,1) := by decide +kernel

inductive Repertory where
  | five | qing | yayue | yanyue
  deriving DecidableEq

namespace Repertory

def size : Repertory → ℕ
  | .five => 5
  | _ => 7

def notes : (r : Repertory) → Fin r.size → Lu
  | .five => pentatonic
  | .qing => heptatonic
  | .yayue => ya
  | .yanyue => yan

def offset : Repertory → Lu
  | .five | .qing => 0
  | .yayue => 5
  | .yanyue => 7

private theorem normalized (a : Fin n → Lu) {k : ℕ} (b : Fin k → Lu) (g h : Lu) :
    collection a g = collection b h ↔ collection a (g-h) = collection b 0 := by
  have shift (x : Lu) : x ∈ collection a (g-h) ↔ h+x ∈ collection a g := by
    simp only [collection, Finset.mem_image]
    apply exists_congr
    intro i
    rw [← add_left_cancel_iff (a := h), ← add_assoc, add_sub_cancel]
  have base (x : Lu) : x ∈ collection b 0 ↔ h+x ∈ collection b h := by
    simp [collection]
  constructor
  · intro e; ext x; rw [shift, base, e]
  · intro e; ext x
    have hx := (shift (x-h)).symm.trans ((Finset.ext_iff.mp e _).trans (base (x-h)))
    simpa using hx

set_option maxHeartbeats 4000000 in
private theorem offsets (r s : Repertory) : ∀ d : Lu,
    collection r.notes d = collection s.notes 0 ↔
      r.size = s.size ∧ d = r.offset - s.offset := by
  cases r <;> cases s <;> decide +kernel

theorem same_collection (r s : Repertory) (g h : Lu) :
    collection r.notes g = collection s.notes h ↔
      r.size = s.size ∧ g - h = r.offset - s.offset := by
  rw [normalized, offsets]

theorem different_tonic (r s : Repertory) (m : Mode r.size) (p : Mode s.size) :
    (collection r.notes m.1 = collection s.notes p.1 ∧ tonic r.notes m ≠ tonic s.notes p) ↔
      r.size = s.size ∧ m.1 - p.1 = r.offset - s.offset ∧
      r.offset + r.notes m.2 ≠ s.offset + s.notes p.2 := by
  rw [same_collection, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun eq ↦ ?_
  have h : m.1 - r.offset = p.1 - s.offset := by
    have e := congrArg (fun z ↦ z + p.1 - r.offset) eq
    simpa only [sub_add_cancel, sub_eq_add_neg, add_assoc, add_comm, add_left_comm,
      add_neg_cancel_left, add_neg_cancel, add_zero] using e
  have a : m.1 = (m.1 - r.offset) + r.offset := (sub_add_cancel _ _).symm
  have b : p.1 = (p.1 - s.offset) + s.offset := (sub_add_cancel _ _).symm
  unfold tonic
  rw [a, b, h, add_assoc, add_assoc, ne_eq, ne_eq, add_right_inj]

theorem common_example :
    collection ya 5 = collection yan 7 ∧ tonic ya (5,0) ≠ tonic yan (7,0) ∧
    tonic ya (5,1) = tonic yan (7,0) := by decide +kernel

end Repertory

def relative (f : YanYue → Lu) (i j : YanYue) := f i - f j

theorem anchored (f g : YanYue → Lu) (i : YanYue) (h : ∀ j, relative f j i = relative g j i) :
    f = g ↔ f i = g i := by
  refine ⟨fun e ↦ by rw [e], fun e ↦ funext fun j ↦ ?_⟩
  simpa [relative, e] using h j

theorem name_ambiguity (f : YanYue → Lu) (i : YanYue) :
    ∃ g : YanYue → Lu, (∀ j k, relative f j k = relative g j k) ∧
      (yanYueName i, f i) ≠ (yanYueName i, g i) := by
  refine ⟨fun j ↦ 1 + f j, fun j k ↦ by simp [relative], ?_⟩
  intro e
  have h : (0 : Lu) + f i = 1 + f i := (zero_add _).trans (congrArg Prod.snd e)
  exact (by decide : (0 : Lu) ≠ 1) (add_right_cancel h)

structure Reading where
  skeleton : Finset Lu
  finalTone : Lu
  auxiliary : Finset Lu

abbrev admits (r : Reading) (s : Finset Lu) (z : Lu) (a : Finset Lu) :=
  s ⊆ r.skeleton ∧ z = r.finalTone ∧ a ⊆ r.auxiliary

theorem distinguish (borrow modulation : Reading) (s a : Finset Lu) (z : Lu)
    (h : admits borrow s z a) :
    (admits borrow s z a ∧ ¬ admits modulation s z a) ↔
      (∃ x ∈ s, x ∉ modulation.skeleton) ∨ z ≠ modulation.finalTone ∨
      (∃ x ∈ a, x ∉ modulation.auxiliary) := by
  rw [and_iff_right h]
  simp only [admits, Finset.subset_iff]
  grind

theorem shared_evidence :
    admits ⟨{0,2},0,{5}⟩ {0} 0 ∅ ∧ admits ⟨{0,7},0,{6}⟩ {0} 0 ∅ := by decide +kernel

def normalizeZhi (s : String) := if s = "質未" ∨ s = "質末" then "质末" else s

theorem zhi_variant : normalizeZhi "質未" = jingfangName 48 ∧
    normalizeZhi "質末" = jingfangName 48 ∧ jingfangName 59 = "南事" := by decide +kernel

theorem shen_distribution (one two three : ℕ) (rows : one + two + three = 8) :
    3 * 4 + one + 2 * two + 3 * three = 28 ↔ one = three ∧ one ≤ 4 := by omega

theorem shen_fibers (k : ℕ) :
    (∃ b c : ℕ, k + b + c = 8 ∧ 3 * 4 + k + 2 * b + 3 * c = 28) ↔ k ≤ 4 := by
  constructor
  · rintro ⟨b,c,h,g⟩; omega
  · intro h; exact ⟨8 - 2*k,k,by omega⟩

theorem tang_song_order : yanYueName (6,1) = "林鍾商" ∧ yanYueName (6,1) ≠ "越調" ∧
    yanYueName (0,1) = "越調" := by decide +kernel

end Musiclib.Global.Chinese
