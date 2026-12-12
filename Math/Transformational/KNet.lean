import Math.SetTheory.Basic
import Mathlib.Combinatorics.Quiver.Path

/-! # 同一有向图上的 K-net 与递归网络

正同构固定所有移调，负同构反转移调量。两者对倒影轴指标还允许一个共同的平移。
由边到路径均按行进次序左乘。顶点的对应关系用共享的图给定。
-/

namespace Musiclib.Transformational
open Musiclib.Math.SetTheory Musiclib.Core

variable {V : Type} [Quiver V]

structure KNet (V : Type) [Quiver V] where
  pitch : V → PitchClass12
  label : {x y : V} → (x ⟶ y) → TI
  sound : ∀ {x y : V} (e : x ⟶ y), label e • pitch x = pitch y

namespace KNet

def path (N : KNet V) {x y : V} : Quiver.Path x y → TI
  | .nil => 1
  | .cons p e => N.label e * N.path p

theorem path_sound (N : KNet V) {x y : V} (p : Quiver.Path x y) :
    N.path p • N.pitch x = N.pitch y := by
  induction p with
  | nil => simp [path]
  | cons p e ih => rw [path, mul_smul, ih, N.sound]

theorem path_comp (N : KNet V) {x y z : V} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    N.path (p.comp q) = N.path q * N.path p := by
  induction q with
  | nil => simp [path]
  | cons q e ih => simp [path, ih, mul_assoc]

/-- `g` 对倒影指标按它在音高类上的作用变换，对移调量只保留其线性部分。-/
def relabel (g : TI) : TI → TI
  | .r a => T (g • a - g • (0 : PitchClass12))
  | .sr a => I (g • (-a))

set_option maxHeartbeats 3200000 in
theorem relabel_mul : ∀ g x y : TI, relabel g (x*y) = relabel g x * relabel g y := by
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem relabel_comp : ∀ g h x : TI, relabel (g*h) x = relabel g (relabel h x) := by
  decide +kernel

@[simp] theorem relabel_one : ∀ x : TI, relabel 1 x = x := by decide +kernel

def Related (g : TI) (N M : KNet V) :=
  ∀ {x y : V} (e : x ⟶ y), relabel g (N.label e) = M.label e

def Strong (N M : KNet V) := Related 1 N M
def Positive (N M : KNet V) := ∃ a, Related (T a) N M
def Negative (N M : KNet V) := ∃ a, Related (I a) N M
def Isography (N M : KNet V) := Positive N M ∨ Negative N M

theorem signed_iff (N M : KNet V) : Isography N M ↔ ∃ g, Related g N M := by
  constructor
  · rintro (⟨a,h⟩|⟨a,h⟩)
    · exact ⟨T a,h⟩
    · exact ⟨I a,h⟩
  · rintro ⟨g,h⟩
    cases g with
    | r a => exact .inl ⟨a,h⟩
    | sr a => exact .inr ⟨-a,by intro x y e; simpa [I] using h e⟩

theorem related_refl (N : KNet V) : Related 1 N N := fun _ ↦ relabel_one _

theorem related_symm {N M : KNet V} {g : TI} (h : Related g N M) : Related g⁻¹ M N := by
  intro x y e
  rw [← h e, ← relabel_comp, inv_mul_cancel, relabel_one]

theorem related_trans {N M L : KNet V} {g f : TI} (h : Related g N M) (k : Related f M L) :
    Related (f*g) N L := by
  intro x y e
  rw [relabel_comp, h e, k e]

theorem strong_equivalence : Equivalence (Strong (V := V)) where
  refl := related_refl
  symm h := by intro x y e; simpa using related_symm h e
  trans h k := by intro x y e; simpa using related_trans h k e

theorem positive_equivalence : Equivalence (Positive (V := V)) where
  refl N := ⟨0, related_refl N⟩
  symm := by
    rintro N M ⟨a,h⟩
    exact ⟨-a, related_symm h⟩
  trans := by
    rintro N M L ⟨a,h⟩ ⟨b,f⟩
    exact ⟨b+a, related_trans h f⟩

theorem negative_comp {N M L : KNet V} (h : Negative N M) (f : Negative M L) : Positive N L := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,f⟩ := f
  have he : ∀ a b : PitchClass12, T (b-a) = I b * I a := by decide +kernel
  exact ⟨b-a, by rw [he]; exact related_trans h f⟩

theorem isography_equivalence : Equivalence (Isography (V := V)) where
  refl N := (signed_iff _ _).mpr ⟨1,related_refl N⟩
  symm h := by
    obtain ⟨g,hg⟩ := (signed_iff _ _).mp h
    exact (signed_iff _ _).mpr ⟨g⁻¹, related_symm hg⟩
  trans h k := by
    obtain ⟨g,hg⟩ := (signed_iff _ _).mp h
    obtain ⟨f,hf⟩ := (signed_iff _ _).mp k
    exact (signed_iff _ _).mpr ⟨f*g, related_trans hg hf⟩

/-- 高一层的每条边标注两个子网络之间的同构。-/
inductive Hyper (V : Type) [Quiver V] where
  | leaf (base : KNet V)
  | layer (outer : KNet V) (child : V → Hyper V)

def Hyper.root : Hyper V → KNet V
  | .leaf N => N
  | .layer N _ => N

def Hyper.Coherent : Hyper V → Prop
  | .leaf _ => True
  | .layer N c => (∀ v, (c v).Coherent) ∧
      ∀ {x y : V} (e : x ⟶ y), Related (N.label e) (c x).root (c y).root

theorem hyper_path {N : KNet V} {c : V → Hyper V} (h : (Hyper.layer N c).Coherent)
    {x y : V} (p : Quiver.Path x y) : Related (N.path p) (c x).root (c y).root := by
  rw [Hyper.Coherent] at h
  induction p with
  | nil => exact related_refl _
  | cons p e ih => exact related_trans ih (h.2 e)

end KNet
end Musiclib.Transformational
