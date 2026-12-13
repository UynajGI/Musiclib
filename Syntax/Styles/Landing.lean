import Syntax.Styles.Bebop

namespace Musiclib.Syntax.Styles.Bebop
open Musiclib.Syntax.Jazz

def approaches (r : Rules) (a b : Accent) : List ℕ :=
  (List.range (b.pitch + 3)).filter fun x ↦
    decide (Link r ⟨a,x⟩ b ∧ Tone b.chord b.pitch)

theorem mem_approaches (r : Rules) (a b : Accent) (x : ℕ) :
    x ∈ approaches r a b ↔ Link r ⟨a,x⟩ b ∧ Tone b.chord b.pitch := by
  rw [approaches, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have bound : x ≤ b.pitch + 2 := h.1.2.2.1.1
  omega

theorem solo_iff (r : Rules) (a b : Accent) (x : ℕ) :
    Solo r [a.chord,b.chord] b [⟨a,x⟩] ↔ x ∈ approaches r a b := by
  rw [mem_approaches]
  simp [Solo, chain]
  intro _
  exact ⟨of_decide_eq_true, fun h ↦ decide_eq_true h⟩

abbrev Encloses (r : Rules) (a b : Accent) (x y : ℕ) :=
  Link r ⟨a,x⟩ b ∧ Link r ⟨a,y⟩ b ∧ Tone b.chord b.pitch ∧ Within r.maxLeap x y ∧
    ((x < b.pitch ∧ b.pitch < y) ∨ (y < b.pitch ∧ b.pitch < x))

theorem enclosure_iff (r : Rules) (a b : Accent) :
    (∃ x y, Encloses r a b x y) ↔ ∃ x ∈ approaches r a b, ∃ y ∈ approaches r a b,
      x < b.pitch ∧ b.pitch < y ∧ y ≤ x + r.maxLeap := by
  simp only [mem_approaches]
  constructor
  · rintro ⟨x,y,hx,hy,t,⟨u,v⟩,⟨l,h⟩ | ⟨l,h⟩⟩
    · exact ⟨x,⟨hx,t⟩,y,⟨hy,t⟩,l,h,v⟩
    exact ⟨y,⟨hy,t⟩,x,⟨hx,t⟩,l,h,u⟩
  rintro ⟨x,⟨hx,t⟩,y,⟨hy,_⟩,l,h,v⟩
  exact ⟨x,y,hx,hy,t,⟨by omega,v⟩,.inl ⟨l,h⟩⟩

theorem narrow {r : Rules} (h : r.maxLeap ≤ 1) (a b : Accent) :
    ¬∃ x y, Encloses r a b x y := by
  rw [enclosure_iff]
  rintro ⟨x,_,y,_,l,u,d⟩
  omega

abbrev GuideStep (k p q : PC) :=
  p ∈ guide (k+7) ∧ q ∈ [k,k+4,k+7,k+11] ∧ (p+1 = q ∨ q+1 = p)

theorem guide_iff : ∀ k p q : PC,
    GuideStep k p q ↔ (p = k+11 ∧ q = k) ∨ (p = k+5 ∧ q = k+4) := by decide +kernel

theorem guide_substitute (k p q : PC) :
    GuideStep k p q ↔ p ∈ guide (k+7+6) ∧ q ∈ [k,k+4,k+7,k+11] ∧
      (p+1 = q ∨ q+1 = p) := by
  unfold GuideStep
  rw [(tritone_substitution (k+7)).1]

def walks (r : Rules) (root : Bool) (c : Chord) (a : ℕ) (goal : Accent) : List WalkingBar :=
  (List.range (a + r.maxLeap + 1)).flatMap fun b ↦
    (List.range (b + r.maxLeap + 1)).flatMap fun d ↦
      ((approaches r ⟨c,d⟩ goal).filter fun e ↦
        decide (Walking r root c ⟨a,b,d,e⟩ goal)).map fun e ↦ ⟨a,b,d,e⟩

theorem mem_walks (r : Rules) (root : Bool) (c : Chord) (a : ℕ) (goal : Accent)
    (bar : WalkingBar) : bar ∈ walks r root c a goal ↔ bar.one = a ∧ Walking r root c bar goal := by
  simp only [walks, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, mem_approaches]
  constructor
  · rintro ⟨b,_,d,_,e,⟨_,h⟩,rfl⟩
    exact ⟨rfl,h⟩
  rcases bar with ⟨x,b,d,e⟩
  rintro ⟨heq,h⟩
  change x = a at heq
  subst x
  have first : b ≤ a + r.maxLeap := h.2.2.1.1.2
  have second : d ≤ b + r.maxLeap := h.2.2.1.2.2
  exact ⟨b,by omega,d,by omega,e,⟨h.2.2.2,h⟩,rfl⟩

theorem walk_extreme {r : Rules} {root : Bool} {c : Chord} {bar : WalkingBar} {goal : Accent}
    (h : Walking r root c bar goal) (eq : goal.pitch = bar.one + 3 * r.maxLeap + 2) :
    bar.two = bar.one + r.maxLeap ∧ bar.three = bar.two + r.maxLeap ∧
    bar.four = bar.three + r.maxLeap ∧ goal.pitch = bar.four + 2 := by
  have h₁ : bar.two ≤ bar.one + r.maxLeap := h.2.2.1.1.2
  have h₂ : bar.three ≤ bar.two + r.maxLeap := h.2.2.1.2.2
  have h₃ : bar.four ≤ bar.three + r.maxLeap := h.2.2.2.1.2.1.2
  have h₄ : goal.pitch ≤ bar.four + 2 := h.2.2.2.1.2.2.1.2
  omega

namespace Landing
private def g : Chord := ⟨7,.dominant7⟩
private def c : Chord := ⟨0,.major7⟩

theorem enclosure :
    approaches standard ⟨g,71⟩ ⟨c,72⟩ = [71,73,74] ∧
    Encloses standard ⟨g,71⟩ ⟨c,72⟩ 73 71 ∧
    approaches standard ⟨g,71⟩ ⟨c,73⟩ = [] ∧
    GuideStep 0 11 0 ∧ GuideStep 0 5 4 ∧ ¬∃ q, GuideStep 0 7 q := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem unreachable :
    Within (3 * standard.maxLeap + 2) 43 60 ∧ Tone c 60 ∧
    (∃ bar : WalkingBar, bar.one = 43 ∧ Walking standard true g bar ⟨c,48⟩) ∧
    ¬∃ bar : WalkingBar, bar.one = 43 ∧ Walking standard true g bar ⟨c,60⟩ := by
  refine ⟨by decide, by decide, ⟨⟨43,45,47,49⟩, rfl, by decide⟩, ?_⟩
  rintro ⟨⟨a,b,d,e⟩,ha,h⟩
  change a = 43 at ha
  subst a
  obtain ⟨hb,hd,he,_⟩ := walk_extreme h rfl
  change b = 43 + 5 at hb
  change d = b + 5 at hd
  change e = d + 5 at he
  subst b d e
  exact (by decide +kernel : ¬ Walking standard true g ⟨43,48,53,58⟩ ⟨c,60⟩) h

end Landing
end Musiclib.Syntax.Styles.Bebop
