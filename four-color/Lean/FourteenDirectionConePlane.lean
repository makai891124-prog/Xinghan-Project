import FourteenCommonFrameResult

/-! 把整批允许的转角读作齐次半平面交。只用内积、行列式与符号。 -/

namespace Xinghan.Joint.DirectionCone

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (area dot norm)
variable {p q r s₀ t b u₀ : Point} {L D : List Point}

def left (p : Point) : Point := (-p.2,p.1)
def right (p : Point) : Point := (p.2,-p.1)

def accepts (L : List Point) (b : Point) := ∀ p, p ∈ L → 0 ≤ dot b p
def possible (L : List Point) := ∃ b, b ≠ (0,0) ∧ accepts L b

theorem ccw (p q : Point) : dot (left p) q = area p q := by
  simp only [dot,left,area]
  grind only

theorem cw (p q : Point) : dot (right p) q = area q p := by
  simp only [dot,right,area]
  grind only

theorem left_ne (h : p ≠ (0,0)) : left p ≠ (0,0) := by
  intro k
  simp only [left,Prod.mk.injEq] at k
  exact h (Prod.ext k.2 (by dsimp only; omega))

theorem right_ne (h : p ≠ (0,0)) : right p ≠ (0,0) := by
  intro k
  simp only [right,Prod.mk.injEq] at k
  exact h (Prod.ext (by dsimp only; omega) k.1)

theorem skew (p q : Point) : area p q = -area q p := by
  simp only [area]
  grind only

theorem zero (p : Point) : area p p = 0 := by
  have := skew p p
  omega

theorem origin (p : Point) : area p (0,0) = 0 ∧ area (0,0) p = 0 := by
  simp [area]

theorem triple (p q r b : Point) :
    dot b p * area q r + dot b q * area r p + dot b r * area p q = 0 := by
  simp only [dot,area]
  grind only

theorem order (p q r s₀ : Point) :
    area p r * area q s₀ =
      area p q * area r s₀ + area p s₀ * area q r := by
  simp only [area]
  grind only

theorem parallel (p q r : Point) :
    norm p * area r q = dot p r * area p q - dot p q * area p r := by
  simp only [dot,area,norm]
  grind only

theorem nonneg {a c : Int} (u : 0 < a) (v : 0 ≤ a*c) : 0 ≤ c := by
  by_cases h : c < 0
  · have k := Int.mul_pos u (show 0 < -c by omega)
    rw [Int.mul_neg] at k
    omega
  omega

theorem trans (x : 0 < area p q) (y : 0 < area p r) (z : 0 < area p s₀)
    (u : 0 ≤ area q r) (v : 0 ≤ area r s₀) : 0 ≤ area q s₀ := by
  apply nonneg y
  rw [order]
  exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt x) v) (Int.mul_nonneg (Int.le_of_lt z) u)

end Xinghan.Joint.DirectionCone
