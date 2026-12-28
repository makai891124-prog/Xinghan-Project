import FourteenCreaseResult

/-! 把三个剩余类读成负一、零、正一。每一份实现的边界沿三个方向走一个整数圈数。 -/

namespace Xinghan.Joint.Winding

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

def mid (x : Int) := (x + 1) % 3 - 1

def sum5 (Q : Seat → Int) := Q .p + Q .q + Q .r + Q .s + Q .t
def steps (Q : Seat → Int) := sum5 (fun i => mid (Q i))
def winding (Q : Seat → Int) := steps Q / 3

theorem mid_mod (x : Int) : mid x % 3 = x % 3 := by unfold mid; omega

theorem mid_range (x : Int) : -1 ≤ mid x ∧ mid x ≤ 1 := by unfold mid; omega

theorem mid_nonzero (x : Int) (u : x % 3 ≠ 0) : signed (mid x) := by
  unfold mid signed
  omega

theorem at_start (Q : Seat → Int) (o : Seat) :
    sum5 Q = Q o + Q (next o) + Q (next (next o)) +
      Q (next (next (next o))) + Q (next (next (next (next o)))) := by
  cases o <;> simp only [sum5,next] <;> omega

theorem telescopes (Q : Seat → Int) :
    sum5 (fun o => Q (back o) - Q o) = 0 := by
  simp only [sum5,back,atSeat,next]
  omega

theorem integral (m : Completion.scene G s v Y fs) (r : reads fs (observed g) σ) :
    steps (rim Y fs σ) = 3 * winding (rim Y fs σ) := by
  let d := fun i => direction (g (Y i)) (g (Y (next i)))
  have p (o : Seat) : mid (rim Y fs σ o) % 3 = (d (back o) - d o) % 3 := by
    rw [mid_mod,outside m r]
    unfold d
    rw [next_back,dir_symm (g (Y (back o)))]
    omega
  have h : steps (rim Y fs σ) % 3 = 0 := by
    have b := telescopes d
    have i := p .p
    have j := p .q
    have k := p .r
    have l := p .s
    have n := p .t
    simp only [steps,sum5] at *
    omega
  unfold winding
  omega

end Xinghan.Joint.Winding
