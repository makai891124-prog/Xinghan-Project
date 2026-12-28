import FourteenCubicCube

/-! 任意五个外读数都可代入。闭合时，模九立方和给出整数绕数的三倍。 -/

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

def third (Q : Seat → Int) := sum5 (fun i => cube (Q i))

def closed (Q : Seat → Int) := sum5 Q % 3 = 0

theorem lift9 (Q : Seat → Int) : third Q % 9 = steps Q % 9 := by
  have a := cube_mid (Q .p)
  have b := cube_mid (Q .q)
  have c := cube_mid (Q .r)
  have d := cube_mid (Q .s)
  have e := cube_mid (Q .t)
  simp only [third,steps,sum5]
  omega

theorem steps3 (Q : Seat → Int) : steps Q % 3 = sum5 Q % 3 := by
  have a := mid_mod (Q .p)
  have b := mid_mod (Q .q)
  have c := mid_mod (Q .r)
  have d := mid_mod (Q .s)
  have e := mid_mod (Q .t)
  simp only [steps,sum5]
  omega

theorem actual (m : Completion.scene G s v Y fs) (a : balanced Y fs σ) :
    closed (rim Y fs σ) := by
  have h := (run m a).closed
  unfold closed
  rw [← steps3]
  omega

theorem lift_winding (q : closed Q) : third Q % 9 = (3 * winding Q) % 9 := by
  rw [lift9]
  have h := steps3 Q
  unfold closed at q
  unfold winding
  omega

theorem result (m : Completion.scene G s v Y fs) (a : balanced Y fs σ) :
    gates (rim Y fs σ) ↔ third (rim Y fs σ) % 9 ≠ 0 := by
  rw [value m a,lift_winding (actual m a)]
  have h : -1 ≤ winding (rim Y fs σ) ∧ winding (rim Y fs σ) ≤ 1 := by
    have z := run m a
    by_cases g : gates (rim Y fs σ)
    · have := z.odd g
      unfold signed at this
      omega
    rw [z.even g]
    omega
  omega

end Xinghan.Joint.Cubic
