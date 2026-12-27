import ThirteenBoundaryCoreIntrinsic

/-! 一段路只有起终点可见时，两端在表上直接相邻。 -/

namespace Xinghan.Joint.BoundaryCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl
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


theorem shortcut (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (off : ∀ i, Y i ≠ z)
    (m : Seen fs z) (n : Seen fs a) (ne : z ≠ a)
    (p : Walk G.edge (fun i => Seen fs i → i = z ∨ i = a) z a) :
    touches fs z a := by
  apply Classical.byContradiction
  intro l
  obtain ⟨b,e,g⟩ := first_hit (reverse_walk p) ne.symm
  have patch : Patch fs Y z (touches fs z) :=
    ⟨by obtain ⟨x,y,d⟩ := m; exact ⟨_,cyclic_edge d⟩,
      fun _ => id,fun _ e => entry (turn e),fun i _ => off_border off i,
      intrinsic_links w q z⟩
  apply no_back_door w q patch n ⟨ne.symm,l⟩
  refine ⟨b,e,Fixed.stay_inside g ?_⟩
  intro i h
  obtain ⟨r,s⟩ := h.ends
  exact ⟨s,fun t => l ((r (touched_seen (touched_flip t))).resolve_left s ▸ t)⟩

theorem direct (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (off : ∀ i, Y i ≠ z)
    (m : Seen fs z) (n : Seen fs a) (e : G.edge z a) : touches fs z a :=
  shortcut w q off m n (by rintro rfl; exact G.irr _ e)
    (.step (.start (fun _ => .inl rfl)) (.inl e) (fun _ => .inr rfl))

end Xinghan.Joint.BoundaryCore
