import FourteenCubicPower

/-! 三次式的三次混合差分只看三份增量逐项乘积。区分加法空间中的试探与真实符号场。 -/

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

def plus (Q R : Seat → Int) := fun i => Q i + R i

theorem closed.add (a : closed Q) (b : closed R) : closed (plus Q R) := by
  simp only [closed,sum5,plus] at *
  omega

def mixed3 (F : (Seat → Int) → Int) (Q R S T : Seat → Int) :=
  F (plus (plus (plus Q R) S) T) - F (plus (plus Q R) S) -
    F (plus (plus Q R) T) - F (plus (plus Q S) T) +
    F (plus Q R) + F (plus Q S) + F (plus Q T) - F Q

def overlap (R S T : Seat → Int) := sum5 (fun i => R i * S i * T i)

theorem third_exact (Q R S T : Seat → Int) :
    mixed3 third Q R S T = 6 * overlap R S T := by
  simp only [mixed3,third,plus,sum5,cube,overlap]
  grind only

theorem polar (a : closed Q) (b : closed R) (c : closed S) (d : closed T) :
    mixed3 winding Q R S T % 3 = (2 * overlap R S T) % 3 := by
  have p := lift_winding a
  have u := lift_winding (a.add b)
  have v := lift_winding (a.add c)
  have w := lift_winding (a.add d)
  have x := lift_winding ((a.add b).add c)
  have y := lift_winding ((a.add b).add d)
  have z := lift_winding ((a.add c).add d)
  have r := lift_winding (((a.add b).add c).add d)
  have h := third_exact Q R S T
  unfold mixed3 at *
  omega

end Xinghan.Joint.Cubic
