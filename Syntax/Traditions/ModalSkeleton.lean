import Syntax.Traditions.Turkish

/-!
文献具名规则：İsmail Hakkı Özkan《RAST》（
https://islamansiklopedisi.org.tr/rast ）记述 Rast 的上行倾向、Nevā 半终止以及
下降时改用 Acem 的变体；`Turkish.seyir` 是本库据此命名的基线判据。
53 格音高表、17/48 枢纽、31 接点、严格三段方向和 0 终止均是本库的 synthetic 模型设定，
不归因于该文献。
本文件的 `SegmentSkeleton` 和 `EndingSkeleton` 是自拟的装饰音模型：`Sublist` 表示
候选含有基线骨干，端点、枢纽和终止音另作硬条件。共同骨干关系允许在基线和候选上
分别加入或删除其余音符。重复音谱例及该关系为 synthetic 假设；变体不要求本身仍通过
`Turkish.seyir` 的严格单调检查，也不宣称是民族音乐学文献对装饰变体的完整描述。
-/

namespace Musiclib.Syntax.Traditions.ModalSkeleton

open Musiclib.Core
open Musiclib.Syntax.Traditions.Modal
open Musiclib.Syntax.Traditions.Turkish

abbrev Melody := Turkish.Melody

def relativeHeights (tonic : ℤ) (p : Melody) : List ℤ :=
  heights (relative tonic p)

def table (tonic : ℤ) (p : Melody) : Bool :=
  (relativeHeights tonic p).all (fun k ↦ decide (k ∈ Turkish.rast))

def rastReturn (tonic : ℤ) (p : Melody) : Prop :=
  table tonic p = true ∧ 48 ∈ relativeHeights tonic p

def acemliReturn (tonic : ℤ) (p : Melody) : Prop :=
  (relativeHeights tonic p).all (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
    44 ∈ relativeHeights tonic p

def sameReturnBranch (tonic : ℤ) (base decorated : Melody) : Prop :=
  (rastReturn tonic base ∧ rastReturn tonic decorated) ∨
    (acemliReturn tonic base ∧ acemliReturn tonic decorated)

def SegmentSkeleton (tonic : ℤ) (base decorated : Melody) (hub : ℤ) : Prop :=
  (relativeHeights tonic base).Sublist (relativeHeights tonic decorated) ∧
    (relativeHeights tonic base).head? = (relativeHeights tonic decorated).head? ∧
    (relativeHeights tonic base).getLast? = (relativeHeights tonic decorated).getLast? ∧
    timed decorated = true ∧ table tonic decorated = true ∧
    hub ∈ relativeHeights tonic decorated

def EndingSkeleton (tonic : ℤ) (base decorated : Melody) (terminal : ℤ) : Prop :=
  (relativeHeights tonic base).Sublist (relativeHeights tonic decorated) ∧
    (relativeHeights tonic base).head? = (relativeHeights tonic decorated).head? ∧
    (relativeHeights tonic base).getLast? = some terminal ∧
    (relativeHeights tonic decorated).getLast? = some terminal ∧
    timed decorated = true ∧ sameReturnBranch tonic base decorated

theorem segmentSkeleton_endpoints {tonic : ℤ} {base decorated : Melody} {hub : ℤ}
    (h : SegmentSkeleton tonic base decorated hub) :
    (relativeHeights tonic base).head? = (relativeHeights tonic decorated).head? ∧
      (relativeHeights tonic base).getLast? = (relativeHeights tonic decorated).getLast? :=
  ⟨h.2.1, h.2.2.1⟩

theorem endingSkeleton_endpoints {tonic : ℤ} {base decorated : Melody} {terminal : ℤ}
    (h : EndingSkeleton tonic base decorated terminal) :
    (relativeHeights tonic base).head? = (relativeHeights tonic decorated).head? ∧
      (relativeHeights tonic decorated).getLast? = some terminal :=
  ⟨h.2.1, h.2.2.2.1⟩

theorem segmentSkeleton_candidate_constraints {tonic : ℤ} {base decorated : Melody}
    {hub : ℤ} (h : SegmentSkeleton tonic base decorated hub) :
    timed decorated = true ∧ table tonic decorated = true :=
  ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem endingSkeleton_candidate_constraints {tonic : ℤ} {base decorated : Melody}
    {terminal : ℤ} (h : EndingSkeleton tonic base decorated terminal) :
    timed decorated = true ∧
      ((table tonic base = true ∧ 48 ∈ relativeHeights tonic base ∧
          table tonic decorated = true ∧ 48 ∈ relativeHeights tonic decorated) ∨
       ((relativeHeights tonic base).all (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
          44 ∈ relativeHeights tonic base ∧
          (relativeHeights tonic decorated).all (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
          44 ∈ relativeHeights tonic decorated)) := by
  refine ⟨h.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2 with branch | branch
  · left
    exact ⟨branch.1.1, branch.1.2, branch.2.1, branch.2.2⟩
  · right
    exact ⟨branch.1.1, branch.1.2, branch.2.1, branch.2.2⟩

theorem segmentSkeleton_iff_constraints {tonic : ℤ} {base decorated : Melody} {hub : ℤ} :
    SegmentSkeleton tonic base decorated hub ↔
      (relativeHeights tonic base).Sublist (relativeHeights tonic decorated) ∧
        (relativeHeights tonic base).head? = (relativeHeights tonic decorated).head? ∧
        (relativeHeights tonic base).getLast? = (relativeHeights tonic decorated).getLast? ∧
        timed decorated = true ∧ table tonic decorated = true ∧
        hub ∈ relativeHeights tonic decorated := by
  rfl

theorem endingSkeleton_iff_constraints {tonic : ℤ} {base decorated : Melody}
    {terminal : ℤ} :
    EndingSkeleton tonic base decorated terminal ↔
      (relativeHeights tonic base).Sublist (relativeHeights tonic decorated) ∧
        (relativeHeights tonic base).head? = (relativeHeights tonic decorated).head? ∧
        (relativeHeights tonic base).getLast? = some terminal ∧
        (relativeHeights tonic decorated).getLast? = some terminal ∧
        timed decorated = true ∧
        ((table tonic base = true ∧ 48 ∈ relativeHeights tonic base ∧
            table tonic decorated = true ∧ 48 ∈ relativeHeights tonic decorated) ∨
         ((relativeHeights tonic base).all (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
            44 ∈ relativeHeights tonic base ∧
            (relativeHeights tonic decorated).all (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
            44 ∈ relativeHeights tonic decorated)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      endingSkeleton_candidate_constraints h |>.2⟩
  · rintro ⟨sublist, head, baseLast, decoratedLast, timedOk, branch⟩
    refine ⟨sublist, head, baseLast, decoratedLast, timedOk, ?_⟩
    rcases branch with branch | branch
    · left
      exact ⟨⟨branch.1, branch.2.1⟩, ⟨branch.2.2.1, branch.2.2.2⟩⟩
    · right
      exact ⟨⟨branch.1, branch.2.1⟩, ⟨branch.2.2.1, branch.2.2.2⟩⟩

structure Route where
  tonic : ℤ
  lower : Melody
  upper : Melody
  descent : Melody

def Named (r : Route) : Prop :=
  Turkish.seyir r.tonic r.lower r.upper r.descent = true

def Preserves (r : Route) (lower upper descent : Melody) : Prop :=
  SegmentSkeleton r.tonic r.lower lower 17 ∧
    SegmentSkeleton r.tonic r.upper upper 48 ∧
    EndingSkeleton r.tonic r.descent descent 0

def Recognizes (r : Route) (lower upper descent : Melody) : Prop :=
  Named r ∧ Preserves r lower upper descent

def SameSegmentCore (tonic : ℤ) (core a b : Melody) (hub : ℤ) : Prop :=
  SegmentSkeleton tonic core a hub ∧ SegmentSkeleton tonic core b hub

def SameEndingCore (tonic : ℤ) (core a b : Melody) (terminal : ℤ) : Prop :=
  EndingSkeleton tonic core a terminal ∧ EndingSkeleton tonic core b terminal

def SameSkeletonVariants (r : Route) (lower₁ upper₁ descent₁ lower₂ upper₂ descent₂ : Melody) :
    Prop :=
  SameSegmentCore r.tonic r.lower lower₁ lower₂ 17 ∧
    SameSegmentCore r.tonic r.upper upper₁ upper₂ 48 ∧
    SameEndingCore r.tonic r.descent descent₁ descent₂ 0

theorem recognizes_iff (r : Route) (lower upper descent : Melody) :
    Recognizes r lower upper descent ↔
      Turkish.seyir r.tonic r.lower r.upper r.descent = true ∧
        SegmentSkeleton r.tonic r.lower lower 17 ∧
        SegmentSkeleton r.tonic r.upper upper 48 ∧
        EndingSkeleton r.tonic r.descent descent 0 := by
  rfl

theorem recognizes_iff_all_constraints (r : Route) (lower upper descent : Melody) :
    Recognizes r lower upper descent ↔
      Turkish.seyir r.tonic r.lower r.upper r.descent = true ∧
        ((relativeHeights r.tonic r.lower).Sublist (relativeHeights r.tonic lower) ∧
          (relativeHeights r.tonic r.lower).head? =
            (relativeHeights r.tonic lower).head? ∧
          (relativeHeights r.tonic r.lower).getLast? =
            (relativeHeights r.tonic lower).getLast? ∧
          timed lower = true ∧ table r.tonic lower = true ∧
          17 ∈ relativeHeights r.tonic lower) ∧
        ((relativeHeights r.tonic r.upper).Sublist (relativeHeights r.tonic upper) ∧
          (relativeHeights r.tonic r.upper).head? =
            (relativeHeights r.tonic upper).head? ∧
          (relativeHeights r.tonic r.upper).getLast? =
            (relativeHeights r.tonic upper).getLast? ∧
          timed upper = true ∧ table r.tonic upper = true ∧
          48 ∈ relativeHeights r.tonic upper) ∧
        ((relativeHeights r.tonic r.descent).Sublist (relativeHeights r.tonic descent) ∧
          (relativeHeights r.tonic r.descent).head? =
            (relativeHeights r.tonic descent).head? ∧
          (relativeHeights r.tonic r.descent).getLast? = some 0 ∧
          (relativeHeights r.tonic descent).getLast? = some 0 ∧
          timed descent = true ∧
          ((table r.tonic r.descent = true ∧
              48 ∈ relativeHeights r.tonic r.descent ∧
              table r.tonic descent = true ∧
              48 ∈ relativeHeights r.tonic descent) ∨
           ((relativeHeights r.tonic r.descent).all
                (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
              44 ∈ relativeHeights r.tonic r.descent ∧
              (relativeHeights r.tonic descent).all
                (fun k ↦ decide (k ∈ Turkish.acemli)) = true ∧
              44 ∈ relativeHeights r.tonic descent))) := by
  simp only [recognizes_iff, segmentSkeleton_iff_constraints,
    endingSkeleton_iff_constraints]

theorem recognize_of_named_and_preserves {r : Route} {lower upper descent : Melody}
    (named : Named r) (preserved : Preserves r lower upper descent) :
    Recognizes r lower upper descent := ⟨named, preserved⟩

theorem recognition_unchanged_iff_preservation_unchanged {r : Route}
    (named : Named r) (lower₁ upper₁ descent₁ lower₂ upper₂ descent₂ : Melody) :
    (Recognizes r lower₁ upper₁ descent₁ ↔ Recognizes r lower₂ upper₂ descent₂) ↔
      (Preserves r lower₁ upper₁ descent₁ ↔ Preserves r lower₂ upper₂ descent₂) := by
  simp [Recognizes, named]

theorem same_skeleton_recognition_iff {r : Route} {lower₁ upper₁ descent₁ lower₂ upper₂
    descent₂ : Melody} (named : Named r)
    (same : SameSkeletonVariants r lower₁ upper₁ descent₁ lower₂ upper₂ descent₂) :
    (Recognizes r lower₁ upper₁ descent₁ ↔ Recognizes r lower₂ upper₂ descent₂) := by
  apply (recognition_unchanged_iff_preservation_unchanged named lower₁ upper₁ descent₁
    lower₂ upper₂ descent₂).2
  · constructor
    · intro preserved
      exact ⟨same.1.2, same.2.1.2, same.2.2.2⟩
    · intro preserved
      exact ⟨same.1.1, same.2.1.1, same.2.2.1⟩

theorem relativeHeights_sublist {tonic : ℤ} {small large : Melody}
    (h : small.Sublist large) :
    (relativeHeights tonic small).Sublist (relativeHeights tonic large) := by
  simpa [relativeHeights, relative, shift, heights, List.map_map, Function.comp_def] using
    h.map (fun n : Note .comma ↦ n.height + -tonic)

theorem timed_sublist {small large : Melody} (h : small.Sublist large)
    (largeTimed : timed large = true) : timed small = true := by
  simp only [timed, List.all_eq_true] at largeTimed ⊢
  intro n hn
  exact largeTimed n (h.subset hn)

theorem table_sublist {tonic : ℤ} {small large : Melody}
    (h : (relativeHeights tonic small).Sublist (relativeHeights tonic large))
    (largeTable : table tonic large = true) : table tonic small = true := by
  simp only [table, List.all_eq_true] at largeTable ⊢
  intro k hk
  exact largeTable k (h.subset hk)

theorem sameReturnBranch_of_reduction {tonic : ℤ} {base decorated small : Melody}
    (branch : sameReturnBranch tonic base decorated)
    (reduced : small.Sublist decorated)
    (core : (relativeHeights tonic base).Sublist (relativeHeights tonic small)) :
    sameReturnBranch tonic base small := by
  have reducedHeights := relativeHeights_sublist (tonic := tonic) reduced
  rcases branch with branch | branch
  · left
    refine ⟨branch.1, ?_⟩
    refine ⟨table_sublist reducedHeights branch.2.1, ?_⟩
    exact core.subset branch.1.2
  · right
    refine ⟨branch.1, ?_⟩
    have acemli :
        (relativeHeights tonic small).all (fun k ↦ decide (k ∈ Turkish.acemli)) = true := by
      have htable := branch.2.1
      simp only [List.all_eq_true] at htable ⊢
      intro k hk
      exact htable k (reducedHeights.subset hk)
    refine ⟨acemli, ?_⟩
    exact core.subset branch.1.2

theorem segmentSkeleton_of_reduction {tonic : ℤ} {base decorated small : Melody}
    {hub : ℤ} (skeleton : SegmentSkeleton tonic base decorated hub)
    (reduced : small.Sublist decorated)
    (core : (relativeHeights tonic base).Sublist (relativeHeights tonic small))
    (head : (relativeHeights tonic base).head? = (relativeHeights tonic small).head?)
    (last : (relativeHeights tonic base).getLast? = (relativeHeights tonic small).getLast?)
    (hubMem : hub ∈ relativeHeights tonic small) :
    SegmentSkeleton tonic base small hub := by
  have reducedHeights := relativeHeights_sublist (tonic := tonic) reduced
  refine ⟨core, head, last, timed_sublist reduced skeleton.2.2.2.1,
    table_sublist reducedHeights skeleton.2.2.2.2.1, hubMem⟩

theorem endingSkeleton_of_reduction {tonic : ℤ} {base decorated small : Melody}
    {terminal : ℤ} (skeleton : EndingSkeleton tonic base decorated terminal)
    (reduced : small.Sublist decorated)
    (core : (relativeHeights tonic base).Sublist (relativeHeights tonic small))
    (head : (relativeHeights tonic base).head? = (relativeHeights tonic small).head?)
    (last : (relativeHeights tonic small).getLast? = some terminal) :
    EndingSkeleton tonic base small terminal := by
  refine ⟨core, head, skeleton.2.2.1, last, timed_sublist reduced skeleton.2.2.2.2.1, ?_⟩
  exact sameReturnBranch_of_reduction skeleton.2.2.2.2.2 reduced core

theorem recognizes_of_reduction {r : Route}
    {lower upper descent lower' upper' descent' : Melody}
    (recognized : Recognizes r lower upper descent)
    (lowerReduced : lower'.Sublist lower)
    (upperReduced : upper'.Sublist upper)
    (descentReduced : descent'.Sublist descent)
    (lowerCore : (relativeHeights r.tonic r.lower).Sublist
      (relativeHeights r.tonic lower'))
    (upperCore : (relativeHeights r.tonic r.upper).Sublist
      (relativeHeights r.tonic upper'))
    (descentCore : (relativeHeights r.tonic r.descent).Sublist
      (relativeHeights r.tonic descent'))
    (lowerHead : (relativeHeights r.tonic r.lower).head? =
      (relativeHeights r.tonic lower').head?)
    (lowerLast : (relativeHeights r.tonic r.lower).getLast? =
      (relativeHeights r.tonic lower').getLast?)
    (upperHead : (relativeHeights r.tonic r.upper).head? =
      (relativeHeights r.tonic upper').head?)
    (upperLast : (relativeHeights r.tonic r.upper).getLast? =
      (relativeHeights r.tonic upper').getLast?)
    (descentHead : (relativeHeights r.tonic r.descent).head? =
      (relativeHeights r.tonic descent').head?)
    (descentLast : (relativeHeights r.tonic descent').getLast? = some 0)
    (lowerHub : 17 ∈ relativeHeights r.tonic lower')
    (upperHub : 48 ∈ relativeHeights r.tonic upper') :
    Recognizes r lower' upper' descent' := by
  refine recognize_of_named_and_preserves recognized.1 ⟨?_, ?_, ?_⟩
  · exact segmentSkeleton_of_reduction recognized.2.1 lowerReduced lowerCore lowerHead lowerLast
      lowerHub
  · exact segmentSkeleton_of_reduction recognized.2.2.1 upperReduced upperCore upperHead upperLast
      upperHub
  · exact endingSkeleton_of_reduction recognized.2.2.2 descentReduced descentCore descentHead descentLast

def Route.transpose (d : ℤ) (r : Route) : Route :=
  { tonic := r.tonic + d
    lower := shift d r.lower
    upper := shift d r.upper
    descent := shift d r.descent }

theorem shift_zero (p : Melody) : shift 0 p = p := by
  induction p with
  | nil => rfl
  | cons n p ih => simp [shift]

theorem shift_neg_shift (d : ℤ) (p : Melody) : shift (-d) (shift d p) = p := by
  rw [shift_shift]
  simpa using shift_zero p

theorem timed_shift (d : ℤ) (p : Melody) : timed (shift d p) = timed p := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    change (decide (0 < n.duration) && timed (shift d p)) =
      (decide (0 < n.duration) && timed p)
    rw [ih]

theorem named_transpose {r : Route} (d : ℤ) (named : Named r) :
    Named (r.transpose d) := by
  unfold Named Route.transpose at *
  rw [Turkish.seyir_shift]
  exact named

theorem preserves_transpose {r : Route} {lower upper descent : Melody} (d : ℤ)
    (preserved : Preserves r lower upper descent) :
    Preserves (r.transpose d) (shift d lower) (shift d upper) (shift d descent) := by
  simpa [Preserves, Route.transpose, SegmentSkeleton, EndingSkeleton, sameReturnBranch,
    rastReturn, acemliReturn, table, relativeHeights, timed_shift] using preserved

theorem named_transpose_iff {r : Route} (d : ℤ) :
    Named (r.transpose d) ↔ Named r := by
  constructor
  · intro h
    have h' := named_transpose (r := r.transpose d) (-d) h
    simpa [Route.transpose, shift_neg_shift] using h'
  · exact named_transpose d

theorem preserves_transpose_iff {r : Route} {lower upper descent : Melody} (d : ℤ) :
    Preserves (r.transpose d) (shift d lower) (shift d upper) (shift d descent) ↔
      Preserves r lower upper descent := by
  constructor
  · intro h
    have h' := preserves_transpose (r := r.transpose d) (-d) h
    simpa [Route.transpose, shift_neg_shift] using h'
  · exact preserves_transpose d

theorem recognizes_transpose {r : Route} {lower upper descent : Melody} (d : ℤ)
    (recognized : Recognizes r lower upper descent) :
    Recognizes (r.transpose d) (shift d lower) (shift d upper) (shift d descent) :=
  ⟨named_transpose d recognized.1, preserves_transpose d recognized.2⟩

theorem recognizes_transpose_iff {r : Route} {lower upper descent : Melody} (d : ℤ) :
    Recognizes (r.transpose d) (shift d lower) (shift d upper) (shift d descent) ↔
      Recognizes r lower upper descent := by
  constructor
  · intro h
    have h' := recognizes_transpose (r := r.transpose d) (-d) h
    simpa [Route.transpose, shift_neg_shift] using h'
  · exact recognizes_transpose d

theorem legal_three_segment_transpose_iff {r : Route}
    {lower upper descent : Melody} (d : ℤ) :
    (Named (r.transpose d) ∧
      Preserves (r.transpose d) (shift d lower) (shift d upper) (shift d descent)) ↔
      (Named r ∧ Preserves r lower upper descent) := by
  exact recognizes_transpose_iff d

theorem preserve_common_shift_iff {r : Route} {lower upper descent : Melody} (d : ℤ) :
    Preserves (r.transpose d) (shift d lower) (shift d upper) (shift d descent) ↔
      Preserves r lower upper descent :=
  preserves_transpose_iff d

theorem recognize_common_shift_iff {r : Route} {lower upper descent : Melody} (d : ℤ) :
    Recognizes (r.transpose d) (shift d lower) (shift d upper) (shift d descent) ↔
      Recognizes r lower upper descent :=
  recognizes_transpose_iff d

theorem common_shift_preserves_recognizes_iff {r : Route}
    {lower upper descent : Melody} (d : ℤ) :
    (Preserves (r.transpose d) (shift d lower) (shift d upper) (shift d descent) ∧
      Recognizes (r.transpose d) (shift d lower) (shift d upper) (shift d descent)) ↔
      (Preserves r lower upper descent ∧ Recognizes r lower upper descent) := by
  rw [preserve_common_shift_iff d, recognize_common_shift_iff d]

namespace Example

private def lower : Melody := [⟨0, 1⟩, ⟨9, 1⟩, ⟨17, 1⟩, ⟨31, 1⟩]
private def upper : Melody := [⟨31, 1⟩, ⟨40, 1⟩, ⟨48, 1⟩, ⟨53, 1⟩]
private def descent : Melody := [⟨53, 1⟩, ⟨44, 1⟩, ⟨31, 1⟩, ⟨0, 1⟩]

def rastRoute : Route :=
  { tonic := 0
    lower := lower
    upper := upper
    descent := descent }

theorem named_rast : Named rastRoute := by
  change Turkish.seyir 0 lower upper descent = true
  decide +kernel

private def lowerDecorated : Melody :=
  [⟨0, 1⟩, ⟨9, 1⟩, ⟨9, 1⟩, ⟨17, 1⟩, ⟨17, 1⟩, ⟨31, 1⟩]
private def upperDecorated : Melody :=
  [⟨31, 1⟩, ⟨40, 1⟩, ⟨40, 1⟩, ⟨48, 1⟩, ⟨48, 1⟩, ⟨53, 1⟩]
private def descentDecorated : Melody :=
  [⟨53, 1⟩, ⟨44, 1⟩, ⟨44, 1⟩, ⟨31, 1⟩, ⟨0, 1⟩]

private theorem lower_sublist :
    (relativeHeights 0 lower).Sublist (relativeHeights 0 lowerDecorated) := by
  change ([0, 9, 17, 31] : List ℤ).Sublist [0, 9, 9, 17, 17, 31]
  exact .cons_cons 0 (.cons_cons 9 (.cons 9 (.cons_cons 17
    (.cons 17 (.cons_cons 31 (.refl []))))))

private theorem upper_sublist :
    (relativeHeights 0 upper).Sublist (relativeHeights 0 upperDecorated) := by
  change ([31, 40, 48, 53] : List ℤ).Sublist [31, 40, 40, 48, 48, 53]
  exact .cons_cons 31 (.cons_cons 40 (.cons 40 (.cons_cons 48
    (.cons 48 (.cons_cons 53 (.refl []))))))

private theorem descent_sublist :
    (relativeHeights 0 descent).Sublist (relativeHeights 0 descentDecorated) := by
  change ([53, 44, 31, 0] : List ℤ).Sublist [53, 44, 44, 31, 0]
  exact .cons_cons 53 (.cons_cons 44 (.cons 44 (.cons_cons 31 (.cons_cons 0 (.refl [])))))

theorem decorated_preserves :
    Preserves rastRoute lowerDecorated upperDecorated descentDecorated := by
  unfold Preserves SegmentSkeleton EndingSkeleton
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨lower_sublist, by decide, by decide⟩
  · exact ⟨upper_sublist, by decide, by decide⟩
  · refine ⟨descent_sublist, by decide, by decide, by decide, ?_⟩
    unfold sameReturnBranch rastReturn acemliReturn table relativeHeights
    decide +kernel

theorem decorated_recognized :
    Recognizes rastRoute lowerDecorated upperDecorated descentDecorated :=
  recognize_of_named_and_preserves named_rast decorated_preserves

theorem undecorated_recognized : Recognizes rastRoute lower upper descent := by
  apply recognize_of_named_and_preserves named_rast
  unfold Preserves SegmentSkeleton EndingSkeleton sameReturnBranch rastReturn acemliReturn table
    relativeHeights
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨.refl _, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨.refl _, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨.refl _, by decide, by decide, by decide, by decide, by decide⟩

theorem decorated_and_undecorated_share_skeleton :
    SameSkeletonVariants rastRoute lowerDecorated upperDecorated descentDecorated
      lower upper descent := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨decorated_preserves.1, undecorated_recognized.2.1⟩
  · exact ⟨decorated_preserves.2.1, undecorated_recognized.2.2.1⟩
  · exact ⟨decorated_preserves.2.2, undecorated_recognized.2.2.2⟩

theorem deleting_decorations_preserves_recognition :
    Recognizes rastRoute lowerDecorated upperDecorated descentDecorated ↔
      Recognizes rastRoute lower upper descent :=
  same_skeleton_recognition_iff named_rast decorated_and_undecorated_share_skeleton

private def lowerWithoutHub : Melody := [⟨0, 1⟩, ⟨9, 1⟩, ⟨31, 1⟩]

private theorem lower_without_hub_sublist_false :
    ¬ ([0, 9, 17, 31] : List ℤ).Sublist [0, 9, 31] := by
  intro h
  have hmem : (17 : ℤ) ∈ [0, 9, 31] := h.subset (by simp)
  simp at hmem

theorem deleting_required_hub_fails :
    ¬ SegmentSkeleton rastRoute.tonic rastRoute.lower lowerWithoutHub 17 := by
  intro h
  apply lower_without_hub_sublist_false
  have core := h.1
  change ([0, 9, 17, 31] : List ℤ).Sublist [0, 9, 31] at core
  exact core

theorem deleting_required_hub_not_recognized :
    ¬ Recognizes rastRoute lowerWithoutHub upperDecorated descentDecorated := by
  intro h
  exact deleting_required_hub_fails h.2.1

private def wrongTerminal : Melody :=
  [⟨53, 1⟩, ⟨44, 1⟩, ⟨31, 1⟩, ⟨0, 1⟩, ⟨9, 1⟩]

theorem changing_terminal_fails :
    ¬ EndingSkeleton rastRoute.tonic rastRoute.descent wrongTerminal 0 := by
  intro h
  have hlast := h.2.2.2.1
  change ([53, 44, 31, 0, 9] : List ℤ).getLast? = some 0 at hlast
  simp at hlast

theorem changing_terminal_not_recognized :
    ¬ Recognizes rastRoute lowerDecorated upperDecorated wrongTerminal := by
  intro h
  exact changing_terminal_fails h.2.2.2

theorem decorated_passes_strict_false :
    Recognizes rastRoute lowerDecorated upperDecorated descentDecorated ∧
      Turkish.seyir 0 lowerDecorated upperDecorated descentDecorated = false := by
  refine ⟨decorated_recognized, ?_⟩
  decide +kernel

theorem skeleton_does_not_imply_strict_seyir :
    ¬ ∀ (r : Route) (lower upper descent : Melody),
      Preserves r lower upper descent →
        Turkish.seyir r.tonic lower upper descent = true := by
  intro h
  have hs := h rastRoute lowerDecorated upperDecorated descentDecorated decorated_preserves
  change Turkish.seyir 0 lowerDecorated upperDecorated descentDecorated = true at hs
  have hf : Turkish.seyir 0 lowerDecorated upperDecorated descentDecorated = false := by
    decide +kernel
  rw [hf] at hs
  simp at hs

private def lowerWrongEndpoint : Melody :=
  [⟨0, 1⟩, ⟨9, 1⟩, ⟨9, 1⟩, ⟨17, 1⟩, ⟨17, 1⟩, ⟨31, 1⟩, ⟨40, 1⟩]

theorem changing_segment_endpoint_fails :
    ¬ SegmentSkeleton rastRoute.tonic rastRoute.lower lowerWrongEndpoint 17 := by
  intro h
  have hlast := h.2.2.1
  change ([0, 9, 17, 31] : List ℤ).getLast? =
    ([0, 9, 9, 17, 17, 31, 40] : List ℤ).getLast? at hlast
  simp at hlast

private def lowerForeignPitch : Melody :=
  [⟨0, 1⟩, ⟨9, 1⟩, ⟨16, 1⟩, ⟨17, 1⟩, ⟨31, 1⟩]

theorem foreign_pitch_fails :
    ¬ SegmentSkeleton rastRoute.tonic rastRoute.lower lowerForeignPitch 17 := by
  intro h
  have htable := h.2.2.2.2.1
  change ([0, 9, 16, 17, 31] : List ℤ).all
    (fun k ↦ decide (k ∈ Turkish.rast)) = true at htable
  have hbad : ¬ (([0, 9, 16, 17, 31] : List ℤ).all
      (fun k ↦ decide (k ∈ Turkish.rast)) = true) := by
    decide +kernel
  exact hbad htable

private def lowerZeroTime : Melody :=
  [⟨0, 1⟩, ⟨9, 0⟩, ⟨17, 1⟩, ⟨31, 1⟩]

theorem zero_duration_fails :
    ¬ SegmentSkeleton rastRoute.tonic rastRoute.lower lowerZeroTime 17 := by
  intro h
  have htimed := h.2.2.2.1
  have hbad : timed lowerZeroTime = false := by
    decide +kernel
  rw [hbad] at htimed
  simp at htimed

end Example
end Musiclib.Syntax.Traditions.ModalSkeleton
