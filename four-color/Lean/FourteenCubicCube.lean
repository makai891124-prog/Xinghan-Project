import FourteenWindingResult

/-! 中心代表元模九等于任意代表元的立方。由此把求和与取整的误差读成三次项。 -/

namespace Xinghan.Joint.Cubic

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding

def cube (x : Int) := x*x*x

theorem expand (x y : Int) : cube (x + 3*y) =
    cube x + 9*(x*x*y + 3*x*y*y + 3*y*y*y) := by
  unfold cube
  grind only

theorem cube_mid (t : Int) : cube t % 9 = mid t % 9 := by
  have c : cube (mid t) = mid t := by
    have r := mid_range t
    have d : mid t = -1 ∨ mid t = 0 ∨ mid t = 1 := by omega
    rcases d with d|d|d <;> rw [d] <;> rfl
  have p : cube t = cube (mid t + 3 * ((t + 1) / 3)) := by
    apply congrArg cube
    unfold mid
    omega
  rw [p,expand,c]
  omega

theorem polar_integer (d a b c : Int) :
    cube (d+a+b+c) - cube (d+a+b) - cube (d+a+c) - cube (d+b+c) +
    cube (d+a) + cube (d+b) + cube (d+c) - cube d = 6*a*b*c := by
  unfold cube
  grind only

end Xinghan.Joint.Cubic
