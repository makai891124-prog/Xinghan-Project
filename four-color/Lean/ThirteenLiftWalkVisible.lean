import ThirteenLiftWalkAll

/-! 两端可见时，任意顶点条件的连通性完全由最短表给出，包括外圈根。 -/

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


theorem walk_iff (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Seen fs a) (n : Seen fs b) (J : V → Prop) :
    Walk (cut G v).edge J a b ↔ Walk (support (cut G v) fs).edge J a b :=
  ⟨trim_to_table q.1 (fun _ _ _ _ => hidden_shortcut w q) m n,
    keep_walk (G := support (cut G v) fs) (fun _ _ e => e.1)⟩

theorem visible_iff (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Seen fs a) (n : Seen fs b) (J : V → Prop) :
    Walk (cut G v).edge J a b ↔
      Walk (cut G v).edge (fun i => Seen fs i ∧ J i) a b :=
  ⟨fun p => inside_support ((walk_iff w q m n J).mp p) m,
    fun p => Fixed.stay_inside p fun _ h => h.ends.2⟩

theorem depends_on_seen (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Seen fs a) (n : Seen fs b)
    (eq : ∀ i, Seen fs i → (K i ↔ J i)) :
    Walk (cut G v).edge K a b ↔ Walk (cut G v).edge J a b := by
  rw [visible_iff w q m n K,visible_iff w q m n J]
  exact ⟨fun h => Fixed.stay_inside h fun _ p =>
      ⟨p.ends.1,(eq _ p.ends.1).mp p.ends.2⟩,
    fun h => Fixed.stay_inside h fun _ p =>
      ⟨p.ends.1,(eq _ p.ends.1).mpr p.ends.2⟩⟩

end Xinghan.Joint.LiftWalk
