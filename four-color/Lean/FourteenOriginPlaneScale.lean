import FourteenMovingOriginChoice

/-! 局部标架可以平移和旋转。整数坐标模型中用正比例代替归一化，避免开平方。 -/

namespace Xinghan.Joint.OriginPlane

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

def along (b p : Point) : Point :=
  (b.1*p.1 - b.2*p.2,b.2*p.1 + b.1*p.2)

def pull (b p : Point) : Point :=
  (b.1*p.1 + b.2*p.2,b.1*p.2 - b.2*p.1)

def norm (b : Point) : Int := b.1*b.1 + b.2*b.2
def scale (k : Int) (p : Point) : Point := (k*p.1,k*p.2)
def dot (p q : Point) := p.1*q.1 + p.2*q.2
def area (p q : Point) := p.1*q.2 - p.2*q.1
def add (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def world (o b p : Point) : Point := add o (along b p)
def localView (o b : Point) (d : Int) (c : Chart) (x : Point) :=
  frame c (pull b (shift (world o b (origin d c.pos)) x))

theorem right_angle (b p q : Point) :
    dot (along b p) (along b q) = norm b * dot p q ∧
    area (along b p) (along b q) = norm b * area p q := by
  simp only [dot,along,area,norm]
  constructor <;> grind only

theorem positive (z : b ≠ (0,0)) : 0 < norm b := by
  unfold norm
  have t (u : Int) : 0 ≤ u*u ∧ (u ≠ 0 → 0 < u*u) := by
    by_cases j : 0 < u
    · have v := Int.mul_pos j j
      omega
    by_cases h : 0 < -u
    · have v := Int.mul_pos h h
      rw [Int.neg_mul_neg] at v
      omega
    rw [show u = 0 by omega]
    decide
  have a := t b.1
  have e := t b.2
  have w : b.1 ≠ 0 ∨ b.2 ≠ 0 :=
    Classical.or_iff_not_imp_left.mpr (fun j n => z (Prod.ext (Classical.byContradiction j) n))
  omega

theorem pullback (b o p q : Point) :
    pull b (shift (world o b q) (world o b p)) = scale (norm b) (shift q p) := by
  apply Prod.ext <;> simp only [world,along,pull,shift,add,scale,norm] <;> grind only

theorem scale_eq (k : Int) (c : Chart) (p : Point) :
    frame c (scale k p) = scale k (frame c p) := by
  obtain ⟨j,u,v⟩ := c
  cases j <;> cases u <;> cases v <;>
    simp [frame,scale,MovingOrigin.tilt,rotate,Int.mul_add,Int.mul_sub,Int.mul_neg]

theorem signs (k : Int) (t : 0 < k) (p : Point) : quadrant (scale k p) = quadrant p := by
  have h (u : Int) : 0 ≤ k*u ↔ 0 ≤ u := by
    constructor
    · intro j
      by_cases v : u < 0
      · have a := Int.mul_pos t (show 0 < -u by omega)
        rw [Int.mul_neg] at a
        omega
      omega
    exact Int.mul_nonneg (by omega)
  simp [quadrant,scale,h]

theorem read (z : b ≠ (0,0)) (o p : Point) (d : Int) (c : Chart) :
    quadrant (localView o b d c (world o b p)) = report d c p := by
  rw [localView,pullback,scale_eq,signs _ (positive z)]
  rfl

end Xinghan.Joint.OriginPlane
