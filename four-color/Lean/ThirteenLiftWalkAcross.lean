import ThirteenLiftWalkRim

/-! 从外圈任一席到隔一席的表外路径，必被该席的表内邻点路径截住。 -/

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

def hidden (fs : List (Face V)) (a b i : V) := Seen fs i → i = a ∨ i = b

theorem turn_hidden (k : Walk G.edge (hidden fs a b) a b) :
    Walk G.edge (hidden fs b a) b a :=
  Fixed.stay_inside (reverse_walk k) fun _ p m => Or.symm (p.ends m)

theorem rim_step (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (i : Seat) : touches fs (Y i) (Y (next i)) :=
  rim_live w m (by cases i <;> simp [border,next])

theorem across_two (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (conn : ConnectedLinks (touches fs) fs) (i : Seat)
    (h : Walk (cut G v).edge (hidden fs (Y i) (Y (next (next i)))) (Y i) (Y (next (next i)))) :
    touches fs (Y i) (Y (next (next i))) := by
  apply Classical.byContradiction
  intro n
  have r := rim_separate (w.view (next i))
  have g := rim_step w m (atSeat i .t)
  rw [show next (atSeat i .t) = i from Shadow.cycle i] at g
  have l := link_path m conn (rim_step w m i) (touched_flip g)
  simp only [Fixed.pos,atSeat,Shadow.cycle] at r
  apply r
  refine ⟨_,_,l,reverse_walk h,?_⟩
  intro a t e
  rcases e (touched_seen (touched_flip t)) with eq|eq
  · exact (cut G v).irr _ (adjacent_table (eq ▸ t) m)
  exact n (eq ▸ t)

end Xinghan.Joint.LiftWalk
