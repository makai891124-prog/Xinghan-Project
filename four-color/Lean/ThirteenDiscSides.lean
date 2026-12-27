import ThirteenDiscArcs

/-! 最短表覆盖每条可见边。补入五条外圈反边，就覆盖两个方向。 -/

namespace Xinghan.Joint.Disc

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate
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


theorem reverse_covered (m : Surface G.edge Y fs)
    (h : (y,x) ∈ fs.flatMap sides) (n : (x,y) ∉ fs.flatMap sides) : (y,x) ∈ border Y := by
  apply positive_mem
  change 0 < total (border Y) (unitEdge y x)
  rw [←side_sum m (unit_skew _ _)]
  exact forward_pos h n

theorem side_length (fs : List (Face V)) : (fs.flatMap sides).length = 3 * fs.length := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    have g : (sides t).length = 3 := rfl
    omega

theorem side_budget (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (r : roster fs s) :
    degreeSum (cut (reduced G v fs) v).edge s ≤ 3 * fs.length + 5 := by
  let H := cut (reduced G v fs) v
  have sub : arcs H s s ⊆ fs.flatMap sides ++ (border Y).map Prod.swap := by
    rintro ⟨x,y⟩ h
    have e := (arcs_mem.mp h).2.2
    have g := (all_edges w q).mpr (reduced_edge.mp e)
    apply List.mem_append.mpr
    apply or_iff_not_imp_left.mpr
    intro n
    obtain ⟨i,m,t|t⟩ := g
    · exact (n (List.mem_flatMap.mpr ⟨_,m,t⟩)).elim
    have f := reverse_covered q.1 (List.mem_flatMap.mpr ⟨_,m,t⟩) n
    exact List.mem_map.mpr ⟨_,f,rfl⟩
  have t := (arcs_once r.1 r.1).length_le_of_subset sub
  rw [arcs_count,List.length_append,side_length,List.length_map] at t
  exact t

end Xinghan.Joint.Disc
