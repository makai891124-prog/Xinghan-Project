import FourteenSelectedWalkResult

/-! 原点若被限制在一条直边的相对内部，整条边无法留在同一闭象限。 -/

namespace Xinghan.Joint.BoundaryOrigin

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}

open DoubleControl (permit)
open RotatingField (half sheet Frame)
variable {X F : Type} {J : F → X → Int × Int} {A : X → Prop} {p q z₀ : X}
  {m n : Int} {j : F}

theorem both_zero {a x y : Int} (mn : 0 < m) (nn : 0 < n) (u : a ≤ x) (v : a ≤ y)
    (h : m * (x-a) + n * (y-a) = 0) : x = a ∧ y = a := by
  have k := Int.mul_nonneg (Int.le_of_lt mn) (show 0 ≤ x-a by omega)
  have t := Int.mul_nonneg (Int.le_of_lt nn) (show 0 ≤ y-a by omega)
  constructor
  · by_cases w : a < x
    · have := Int.mul_pos mn (show 0 < x-a by omega)
      omega
    omega
  by_cases w : a < y
  · have := Int.mul_pos nn (show 0 < y-a by omega)
    omega
  omega

theorem axis (c : Bool) {a x y : Int} (mn : 0 < m) (nn : 0 < n)
    (u : half c a x) (v : half c a y)
    (h : m * (x-a) + n * (y-a) = 0) : x = y := by
  cases c
  · simp only [half,Bool.false_eq_true,ite_false] at u v
    have k := both_zero mn nn (Int.neg_le_neg u) (Int.neg_le_neg v) (by grind only)
    omega
  have k := both_zero mn nn u v h
  omega

def between (j : F) (J : F → X → Int × Int) (p q z₀ : X) :=
  ∃ m n : Int, 0 < m ∧ 0 < n ∧
    m * ((J j p).1 - (J j z₀).1) + n * ((J j q).1 - (J j z₀).1) = 0 ∧
    m * ((J j p).2 - (J j z₀).2) + n * ((J j q).2 - (J j z₀).2) = 0

theorem excluded (k : J j p ≠ J j q) (t : between j J p q z₀)
    (u : A p) (v : A q) (α : Color) :
    ¬ permit (sheet J α) A (j,J j z₀) := by
  intro g
  obtain ⟨m,n,mn,nn,h,b⟩ := t
  exact k (Prod.ext (axis α.1 mn nn (g p u).1 (g q v).1 h)
    (axis α.2 mn nn (g p u).2 (g q v).2 b))

theorem middle (k : J j p ≠ J j q) (t : RotatingField.middle J p q z₀)
    (u : A p) (v : A q) (α : Color) :
    ¬ permit (sheet J α) A (j,J j z₀) := by
  obtain ⟨a,b⟩ := t j
  exact excluded k ⟨1,1,by decide,by decide,by omega,by omega⟩ u v α

end Xinghan.Joint.BoundaryOrigin
