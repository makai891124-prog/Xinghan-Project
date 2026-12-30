import TreeDistance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

lemma dark_arc (a : frame E F n) (b : corners D n)
    (h : e ∈ E ++ F) (s : D e.1 = false) (t : D e.2 = false) : link E F n D e.1 e.2 := by
  obtain ⟨p,m,q,u⟩ := a
  rcases List.mem_append.mp h with h|h
  · have d : e.2 ≠ n+2 := by intro k; rw [k,b.2.2.1] at t; contradiction
    obtain ⟨_,i,j⟩ := p e h
    refine ⟨_,_,flat_arc p m h s t,flat_zero _ _,?_,rfl,by simp⟩
    simp [past,show e.1 < n+2 by omega,show e.2 < n+2 by omega]
  obtain ⟨i,j,_⟩ := q e h
  refine ⟨_,_,flat_zero _ _,flat_arc q u h s t,rfl,?_,by simp⟩
  simp [past,show ¬ e.1 < 1 by omega,show ¬ e.2 < 1 by omega]

def changes (E F : List (ℕ × ℕ)) (n : ℕ) (D : ℕ → Bool) (m : ℕ → Prop) : Prop :=
  complete (E ++ F) (stays D m) ∧ ¬ m 1 ∧ ¬ m (n+3) ∧ (m 0 ↔ ¬ m (n+2))

lemma dark_move (a : frame E F n) (b : corners D n) (j : ¬ link E F n D 0 (n+3)) :
    changes E F n D (fun v => D v = false ∧ link E F n D 0 v) := by
  refine ⟨?_,by simp [b.2.1],fun t => j t.2,by simp [b.1,b.2.2.1,link_self]⟩
  intro e h t
  by_cases s : D e.1 = false
  · have u := t.symm.trans s
    have d := dark_arc a b h s u
    exact ⟨fun k => ⟨u,link_add k.2 d⟩, fun k => ⟨s,link_add k.2 (link_reverse d)⟩⟩
  simp [←t,s]

lemma light_move (h : frame E F n) (k : corners D n) (j : link E F n D 0 (n+3)) :
    ∃ m, changes E F n D m := by
  obtain ⟨a,b,l,r,g,u,v⟩ := j
  have d := v 1
  simp [u,past] at d
  refine ⟨fun i => D i = true ∧ a i = 0,?_,by simp [d],by simp [k.2.2.2],
    by simp [g,k.1,k.2.2.1]⟩
  intro e h₁ h₂
  by_cases c : D e.1 = true
  · have t := h₂.symm.trans c
    have f : a e.1 = a e.2 := by
      rcases List.mem_append.mp h₁ with i|i
      · exact l _ i c t
      have w := r _ i c t
      obtain ⟨p,q,s⟩ := h.2.2.1 _ i
      have ne : e.2 ≠ n+3 := by intro o; rw [o,k.2.2.2] at t; contradiction
      have x := v e.1
      have y := v e.2
      simp only [past,ite_eq_left (show 0 < e.1 by omega),ite_eq_left (show 0 < e.2 by omega),
        ite_eq_right (show ¬ n+3 < e.1 by omega),ite_eq_right (show ¬ n+3 < e.2 by omega)] at x y
      omega
    simp [c,t,f]
  simp [←h₂,c]

/-- Exactly one movable corner is sufficient. This proof depends only on
    the first bits at the shared positions. No colouring is assumed. -/
theorem one_corner (a : frame E F n) (b : corners D n) : ∃ m, changes E F n D m := by
  by_cases j : link E F n D 0 (n+3)
  · exact light_move a b j
  exact ⟨_,dark_move a b j⟩

end Canopy

end Xinghan.Plane
