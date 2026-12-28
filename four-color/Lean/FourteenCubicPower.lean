import FourteenCubicLift

/-! 外圈三阶初等对称式。模三下直接给出绕数，无须先选代表元。 -/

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

def e2 (Q : Seat → Int) :=
  Q .p*(Q .q+Q .r+Q .s+Q .t) + Q .q*(Q .r+Q .s+Q .t) + Q .r*(Q .s+Q .t) + Q .s*Q .t

def e3 (Q : Seat → Int) :=
  Q .p*(Q .q*(Q .r+Q .s+Q .t)+Q .r*(Q .s+Q .t)+Q .s*Q .t) +
  Q .q*(Q .r*(Q .s+Q .t)+Q .s*Q .t) + Q .r*Q .s*Q .t

theorem newton (Q : Seat → Int) :
    third Q = cube (sum5 Q) - 3*sum5 Q*e2 Q + 3*e3 Q := by
  simp only [third,sum5,cube,e2,e3]
  grind only

theorem closed_power (q : closed Q) : winding Q % 3 = e3 Q % 3 := by
  have p := lift_winding q
  have t : third Q % 9 = (3*e3 Q) % 9 := by
    obtain ⟨r,h⟩ := Int.dvd_iff_emod_eq_zero.mpr q
    have e : third Q = 9*(3*r*r*r-r*e2 Q) + 3*e3 Q := by
      rw [newton,h]
      unfold cube
      grind only
    rw [e]
    omega
  omega

theorem cubic_exit (m : Completion.scene G s v Y fs) (a : balanced Y fs σ) :
    gates (rim Y fs σ) ↔ e3 (rim Y fs σ) % 3 ≠ 0 := by
  have q := actual m a
  rw [result m a,lift_winding q,← closed_power q]
  omega

end Xinghan.Joint.Cubic
