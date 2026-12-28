import FourteenLongChainResult

/-! 把四个整数坐标同时投到六个坐标平面。单个三角面的六项满足普吕克关系，两个面的交叉项是四个方向的行列式。 -/

namespace Xinghan.Joint.Exterior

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

structure Point where
  a : Int
  b : Int
  c : Int
  d : Int

structure Six where
  ab : Int
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  cd : Int

def delta (P Q : Point) : Point :=
  ⟨Q.a - P.a,Q.b - P.b,Q.c - P.c,Q.d - P.d⟩

def minors (P Q : Point) : Six :=
  ⟨P.a*Q.b-P.b*Q.a, P.a*Q.c-P.c*Q.a, P.a*Q.d-P.d*Q.a,
    P.b*Q.c-P.c*Q.b, P.b*Q.d-P.d*Q.b, P.c*Q.d-P.d*Q.c⟩

def blank : Six := ⟨0,0,0,0,0,0⟩

def plus (X Z : Six) : Six :=
  ⟨X.ab+Z.ab,X.ac+Z.ac,X.ad+Z.ad,X.bc+Z.bc,X.bd+Z.bd,X.cd+Z.cd⟩

def pf (X : Six) := X.ab * X.cd - X.ac * X.bd + X.ad * X.bc

def volume (X Z : Six) :=
  X.ab*Z.cd - X.ac*Z.bd + X.ad*Z.bc + X.bc*Z.ad - X.bd*Z.ac + X.cd*Z.ab

theorem plucker (P Q : Point) : pf (minors P Q) = 0 := by
  simp only [pf,minors]
  grind only

theorem polarized (X Z : Six) :
    pf (plus X Z) = pf X + pf Z + volume X Z := by
  simp only [pf,plus,volume]
  grind only

theorem symmetric (X Z : Six) : volume X Z = volume Z X := by
  unfold volume
  grind only

theorem linear (X Z T : Six) : volume X (plus Z T) = volume X Z + volume X T := by
  simp only [volume,plus]
  grind only

theorem shared (P Q R : Point) : volume (minors P Q) (minors P R) = 0 := by
  simp only [minors,volume]
  grind only

theorem reversed (P Q : Point) (Z : Six) :
    volume (minors Q P) Z = -volume (minors P Q) Z := by
  simp only [minors,volume]
  grind only

theorem shift (P Q R : Point) :
    minors (delta P Q) (delta P R) = minors (delta Q R) (delta Q P) := by
  simp only [delta,minors,Six.mk.injEq]
  grind only

end Xinghan.Joint.Exterior
