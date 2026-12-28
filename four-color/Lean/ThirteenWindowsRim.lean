import ThirteenWindowsInside

/-! 按物理次序，外圈五条边依次贡献 1、0、1、0、0。 -/

namespace Xinghan.Joint.Windows

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

open Xinghan.Joint.Fourteen (Signal Clip Side gap off weight)
variable {X : Nat → V → Color}

def prescribed (j : Seat) : Signal := fun i => tones (Shadow.raw (role i j)) = tones .D

theorem film.at_rim (f : film G l Y X) (j : Seat) :
    Fourteen.read (dAt X (Y j)) = Fourteen.read (prescribed j) := by
  have h (t : Nat) (e : t ≤ 10) : dAt X (Y j) t = prescribed j t := by
    unfold dAt prescribed
    rw [f.rim t e]
  unfold Fourteen.read
  rw [h 2 (by omega),h 3 (by omega),h 4 (by omega),h 5 (by omega),
    h 6 (by omega),h 7 (by omega),h 8 (by omega),h 9 (by omega),h 10 (by omega)]

def outerEdge (i : Seat) : Int := if i = .p ∨ i = .r then 1 else 0

theorem boundary_value (j : Seat) :
    weight (Fourteen.read (prescribed j)) (Fourteen.read (prescribed (Shadow.next j))) =
      outerEdge j := by
  cases j <;> simp [weight,Fourteen.arrow,Fourteen.Read.west,Fourteen.Read.east,
    Fourteen.Read.north,Fourteen.Read.south,Fourteen.Read.a,Fourteen.Read.h,
    Fourteen.Read.k,off,Fourteen.read,prescribed,role,Shadow.atSeat,Shadow.raw,Shadow.next,
    tones,outerEdge]

theorem film.rim_sum (f : film G l Y X) : lineSum (flow X) (Ten.border Y) = 2 := by
  have h (i : Seat) : flow X (Y i) (Y (Shadow.next i)) = outerEdge i := by
    rw [flow,f.at_rim,f.at_rim,boundary_value]
  have a := h .p
  have b := h .q
  have c := h .r
  have d := h .s
  have e := h .t
  simp [lineSum,Ten.border,outerEdge,Shadow.next] at *
  omega

end Xinghan.Joint.Windows
