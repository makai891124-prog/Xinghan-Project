import ThirteenSmallControlLocked

/-! 沿相邻面连接任意两名表内邻点，避开中心，允许中心在外圈。 -/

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


theorem link_path (surf : Surface G.edge Y fs)
    (conn : ConnectedLinks (touches fs) fs)
    (u : touches fs z x) (t : touches fs z y) :
    Walk G.edge (touches fs z) x y := by
  let K := fun i => Walk G.edge (touches fs z) x i
  apply Classical.byContradiction
  intro n
  obtain ⟨a,b,j,k,h⟩ := conn z K ⟨x,u,.start u⟩ ⟨y,t,n⟩
  exact k (j.step (.inl (travel surf h)) (entry (turn h)))

open Xinghan.Shadow.Seat
open Xinghan.Shadow (next atSeat)

theorem rim_separate (w : Fixed.Wheel G v Y) :
    Kempe.Noncrossing (cut G v).edge (Y p) (Y q) (Y .s) (Y t) := by
  have nd := w.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact five_noncrossing w.planar (w.spoke p) (w.spoke q) (w.spoke r)
    (w.spoke .s) (w.spoke t) (w.ring p) (w.ring q) (w.ring r) (w.ring .s) (w.ring t)
    pr ps qs qt rt

end Xinghan.Joint.LiftWalk
