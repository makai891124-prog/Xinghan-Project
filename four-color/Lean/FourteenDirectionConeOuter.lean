import FourteenDirectionConeObstruction

/-! 在同一开半平面里选出最外侧的一条射线。当该射线不能提供可用转轴，读出四条约束。 -/

namespace Xinghan.Joint.DirectionCone

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (area dot norm)
variable {p q r s₀ t b u₀ : Point} {L D : List Point}

def extreme (p : Point) (L : List Point) (q : Point) :=
  q ∈ L ∧ 0 < area p q ∧ ∀ r, r ∈ L → 0 < area p r → 0 ≤ area r q

theorem outer (p : Point) (L : List Point) :
    (∀ r, r ∈ L → area p r ≤ 0) ∨ ∃ q, extreme p L q := by
  induction L with
  | nil => exact .inl (by simp)
  | cons s D ih =>
    by_cases h : 0 < area p s
    · right
      rcases ih with t|⟨q,k,x,u⟩
      · refine ⟨s,List.mem_cons_self,h,?_⟩
        intro r a b
        rcases List.mem_cons.mp a with rfl|j
        · rw [zero]; exact Int.le_refl _
        have w := t _ j
        omega
      by_cases v : 0 ≤ area q s
      · refine ⟨s,List.mem_cons_self,h,?_⟩
        intro r a b
        rcases List.mem_cons.mp a with rfl|j
        · rw [zero]; exact Int.le_refl _
        exact trans b x h (u _ j b) v
      refine ⟨q,List.mem_cons_of_mem _ k,x,?_⟩
      intro r a b
      rcases List.mem_cons.mp a with rfl|j
      · rw [skew]
        omega
      exact u _ j b
    rcases ih with t|⟨q,k,x,u⟩
    · left
      intro r a
      rcases List.mem_cons.mp a with rfl|j
      · omega
      exact t _ j
    right
    refine ⟨q,List.mem_cons_of_mem _ k,x,?_⟩
    intro r a b
    rcases List.mem_cons.mp a with rfl|j
    · omega
    exact u _ j b

theorem witness (h : ¬possible L) (k : p ≠ (0,0)) :
    ∃ q r s₀, q ∈ L ∧ r ∈ L ∧ s₀ ∈ L ∧ blocked p q r s₀ := by
  obtain ⟨q,m,x,u⟩ := (outer p L).resolve_left (by
    intro v
    apply h
    refine ⟨right p,right_ne k,fun r a => ?_⟩
    rw [cw,skew]
    have w := v r a
    omega)
  have z : q ≠ (0,0) := by
    intro w
    rw [w,(origin p).1] at x
    omega
  have neg : ∀ t, t ≠ (0,0) → ∃ s, s ∈ L ∧ 0 < area s t := by
    intro t a
    apply Classical.byContradiction
    intro d
    apply h
    refine ⟨left t,left_ne a,fun r g => ?_⟩
    have w : ¬0 < area r t := fun y => d ⟨r,g,y⟩
    rw [ccw,skew]
    omega
  obtain ⟨s,v,t⟩ := neg p k
  have bad : ∃ r, r ∈ L ∧ 0 < area q r := by
    apply Classical.byContradiction
    intro d
    apply h
    refine ⟨right q,right_ne z,fun r g => ?_⟩
    have w : ¬0 < area q r := fun y => d ⟨r,g,y⟩
    rw [cw,skew]
    omega
  obtain ⟨r,a,b⟩ := bad
  refine ⟨q,r,s,m,a,v,x,b,?_,t⟩
  have y := skew r p
  by_cases g : 0 < area p r
  · have r₀ := u r a g
    have d := skew r q
    omega
  omega

end Xinghan.Joint.DirectionCone
