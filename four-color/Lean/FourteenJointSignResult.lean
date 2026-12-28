import FourteenJointSignFlip

/-! 奇数个外沿第三点的方向乘积，在无出口的同一张盘上总和必为零。 -/

namespace Xinghan.Joint.JointSign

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
variable {Z U : Seat → V} {ρ τ : Seat → Bool} {i₁ i₂ : Seat}

open RimPhase (state fringe phase roll tick track rooted)
open IndependentFields (shift translate member)
open SignedSum (acc mark)
variable {k₀ : Nat} {P : V → Prop} {X : Type}

open PhaseSteps (opposite feasible)
open Xinghan.Fixed (switchCube cube_nodup)
open AgreeSwitch (flipAt)
variable {P₃ : List X} {F' H' : X → Int}

open SignedSum (change marked nn factor exchange)
open PhaseMass (mass)
variable {F : (Seat → Bool) → Int} {P₄ : (Seat → Bool) → Prop} {is : List Seat}


def product : List Seat → (Seat → Bool) → Int
  | [], _ => 1
  | i :: js, ρ => FiveMoment.spin (ρ i) * product js ρ

theorem turn (is : List Seat) (ρ : Seat → Bool) :
    product is (opposite ρ) = (-1 : Int) ^ is.length * product is ρ := by
  induction is with
  | nil => simp [product]
  | cons i js ih =>
    have d : FiveMoment.spin (opposite ρ i) = -FiveMoment.spin (ρ i) := by
      unfold opposite
      cases ρ i <;> decide
    simp only [product, ih, d, List.length_cons, Int.pow_succ]
    grind only

theorem odd (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (h : is.length = 2 * k₀ + 1) :
    value (cut G v) l Y Z (product is) = 0 := by
  apply vanishes n w d a
  intro ρ
  rw [turn,h,Int.pow_succ,Int.pow_mul, show (-1 : Int) ^ 2 = 1 by decide]
  simp [Int.one_pow]

theorem signal (n : Supports (cut G v) l) (w : Wheel G v Y)
    (a : fringe (cut G v) Y Z) (h : is.length = 2 * k₀ + 1)
    (e : value (cut G v) l Y Z (product is) ≠ 0) :
    DoubleUse G v :=
  Classical.byContradiction fun d => e (odd n w d a h)

end Xinghan.Joint.JointSign
