import ThirteenLiftWalkSeats

/-! 在删轮心图上，任何中途不经过可见点的路都可缩成一条表内边。 -/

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


theorem hidden_shortcut (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Seen fs a) (n : Seen fs b)
    (ne : a ≠ b) (h : Walk (cut G v).edge (hidden fs a b) a b) : touches fs a b := by
  by_cases u : ∀ i, Y i ≠ a
  · exact shortcut w q u m n ne
      (keep_walk (G := cut G v) (fun _ _ e => e.1) h)
  by_cases t : ∀ i, Y i ≠ b
  · exact touched_flip (shortcut w q t n m ne.symm
      (keep_walk (G := cut G v) (fun _ _ e => e.1) (turn_hidden h)))
  obtain ⟨i,r⟩ := not_forall.mp u
  obtain ⟨j,l⟩ := not_forall.mp t
  have x := not_not.mp r
  have y := not_not.mp l
  subst a b
  exact rim_pair w q.1 (intrinsic_links w q) i j ne h

theorem all_edges (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs) :
    touches fs a b ↔ (cut G v).edge a b ∧ Seen fs a ∧ Seen fs b := by
  constructor
  · exact fun h => ⟨adjacent_table h q.1,touched_seen h,touched_seen (touched_flip h)⟩
  rintro ⟨e,m,n⟩
  exact hidden_shortcut w q m n (by rintro rfl; exact (cut G v).irr _ e)
    (.step (.start fun _ => .inl rfl) (.inl e) (fun _ => .inr rfl))

end Xinghan.Joint.LiftWalk
