import FourteenOriginPlaneScale

/-! 检验标架只旋转和正比例缩放。任意边的朝向、任意平移后，两侧小块仍然只读到指定的两种符号。 -/

namespace Xinghan.Joint.OriginPlane

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

def factor (j : Place) : Int :=
  match j with
  | .minus => 1
  | .middle => 2
  | .plus => 1

theorem positive_factor (j : Place) : 0 < factor j := by cases j <;> decide

theorem quarter (a : Color) (p q : Point) :
    dot (rotate a p) (rotate a q) = dot p q ∧
    area (rotate a p) (rotate a q) = area p q := by
  obtain ⟨a,b⟩ := a
  cases a <;> cases b <;> simp only [rotate,dot,area] <;> constructor <;> grind only

theorem orientation (c : Chart) (p q : Point) :
    dot (frame c p) (frame c q) = factor c.pos * dot p q ∧
    area (frame c p) (frame c q) = factor c.pos * area p q := by
  unfold frame
  rw [(quarter _ _ _).1,(quarter _ _ _).2]
  cases c.pos <;> simp only [MovingOrigin.tilt,dot,area,factor] <;> constructor <;> grind only

theorem neighborhood (z : b ≠ (0,0)) (o : Point) (h : α ≠ β)
    (s : upper d p) (t : lower d q) :
    (quadrant (localView o b d (choose α β) (world o b p)),
      quadrant (localView o b d (choose α β) (world o b q))) = (α,β) := by
  rw [read z,read z,MovingOrigin.whole _ s t,MovingOrigin.forward h]

theorem along_edge (o b : Point) (d : Int) (j : Place) :
    area b (shift o (world o b (origin d j))) = 0 := by
  simp only [area,shift,world,along,add,origin]
  grind only

end Xinghan.Joint.OriginPlane
