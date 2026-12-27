import ThirteenBoundaryCoreForest

/-! 删去中心和两名邻点后，可见点仍经原图连至轮心。 -/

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


theorem hub_after_three (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (zx : (cut G v).edge z x) (zy : (cut G v).edge z y)
    (m : Seen fs a) (p : avoid3 z x y a) :
    Walk G.edge (avoid3 z x y) v a := by
  by_cases e : (cut G v).edge x y
  · exact Core.around w q zx zy e m p
  have v₀ : avoid3 z x y v := ⟨Ne.symm zx.2.1,Ne.symm zx.2.2,Ne.symm zy.2.2⟩
  have bd (i j : V) (k : avoid3 z x y i) (f : flow (fs.flatMap sides) i j ≠ 0) :
      Walk G.edge (avoid3 z x y) v i := by
    have b : flow (border Y) i j ≠ 0 := fun g => f ((side_sum q.1 (unit_skew _ _)).trans g)
    rcases net_mem b with h|h
    · exact .step (.start v₀) (.inl (rim_ends w h).2.1) k
    exact .step (.start v₀) (.inl (rim_ends w h).2.2) k
  exact all_reached (minimalFlow.of_min q (rim_clean w)) q.1.1 (forest_if_missing e)
    bd (fun _ _ _ h r l => l.step (.inl (adjacent_table r q.1).1) h) m p

end Xinghan.Joint.BoundaryCore
