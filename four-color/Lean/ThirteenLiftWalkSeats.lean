import ThirteenLiftWalkAcross

/-! 任意两席的表外绕路都能替换，按相对位移旋转读数。 -/

namespace Xinghan.Joint.LiftWalk

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}


open Xinghan.Shadow (next atSeat)

theorem turn_by (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (conn : ConnectedLinks (touches fs) fs) (i j : Seat)
    (n : Y i ≠ Y (atSeat i j))
    (h : Walk (cut G v).edge (hidden fs (Y i) (Y (atSeat i j))) (Y i) (Y (atSeat i j))) :
    touches fs (Y i) (Y (atSeat i j)) := by
  cases j with
  | p => exact (n rfl).elim
  | q => exact rim_step w m i
  | r => exact across_two w m conn i h
  | s =>
    apply touched_flip
    have e := turn_hidden h
    have a : next (next (atSeat i .s)) = i := Shadow.cycle i
    have g := across_two w m conn (atSeat i .s)
    rw [a] at g
    exact g e
  | t =>
    apply touched_flip
    have a := rim_step w m (atSeat i .t)
    rwa [show next (atSeat i .t) = i from Shadow.cycle i] at a

theorem rim_pair (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (conn : ConnectedLinks (touches fs) fs) (i j : Seat)
    (n : Y i ≠ Y j)
    (h : Walk (cut G v).edge (hidden fs (Y i) (Y j)) (Y i) (Y j)) :
    touches fs (Y i) (Y j) := by
  have g := turn_by w m conn i (atSeat (Shadow.back i) j)
  rw [Shadow.redo] at g
  exact g n h

end Xinghan.Joint.LiftWalk
