import FourteenExteriorRim

/-! 只在整数上展开四阶行列式。若四个方向有一条模二线性关系，奇体积将迫使关系中四个系数全为偶数。 -/

namespace Xinghan.Joint.FourDirections

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Exterior (Point Six delta minors pf volume rim tile tiles pairs)

variable {J : V → Point} {X Z : Six} {P Q R : Point}

variable {T M' N' : Point}

def det (P Q R T : Point) := volume (minors P Q) (minors R T)

def plus (P Q : Point) : Point := ⟨P.a+Q.a,P.b+Q.b,P.c+Q.c,P.d+Q.d⟩

def scale (k : Int) (P : Point) : Point := ⟨k*P.a,k*P.b,k*P.c,k*P.d⟩

theorem add (P Q R T M : Point) :
    det (plus P M) Q R T = det P Q R T + det M Q R T := by
  simp only [det,plus,volume,minors]
  grind only

theorem times (k : Int) (P Q R T : Point) :
    det (scale k P) Q R T = k * det P Q R T := by
  simp only [det,scale,volume,minors]
  grind only

theorem repeat_first (Q R T : Point) : det Q Q R T = 0 := by
  have a := Exterior.reversed Q Q (minors R T)
  unfold det
  omega

theorem mid (Q R T : Point) : det R Q R T = 0 := Exterior.shared _ _ _

theorem swap (P Q R T : Point) : det P Q R T = det R T P Q := Exterior.symmetric _ _

theorem flip (P Q R T : Point) : det Q P R T = -det P Q R T := Exterior.reversed _ _ _

theorem last (Q R T : Point) : det T Q R T = 0 := by
  rw [swap,flip T R,mid,Int.neg_zero]

def stack (i j k l : Int) (P Q R T : Point) :=
  plus (plus (scale i P) (scale j Q)) (plus (scale k R) (scale l T))

theorem first (i j k l : Int) (P Q R T : Point) :
    det (stack i j k l P Q R T) Q R T = i * det P Q R T := by
  simp only [stack,add,times,repeat_first,mid,last,Int.mul_zero,Int.add_zero]

theorem left (i j k l : Int) (P Q R T : Point) :
    stack i j k l P Q R T = stack j i k l Q P R T := by
  unfold stack
  have e (a b : Point) : plus a b = plus b a := by simp only [plus,Int.add_comm]
  rw [e (scale i P) (scale j Q)]

theorem sides (i j k l : Int) (P Q R T : Point) :
    stack i j k l P Q R T = stack k l i j R T P Q := by
  simp only [stack,plus,Point.mk.injEq]
  omega

end Xinghan.Joint.FourDirections
