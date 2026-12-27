import ThirteenDiscSides

/-! 把轮心和五根轮辐放回同一张图，使用已证的禁子式平面边数上界。 -/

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


theorem hub_outside (q : Surface (cut G v).edge Y fs) (r : roster fs s) : v ∉ s := by
  intro k
  obtain ⟨i,j,m⟩ := (r.2 v).mp k
  exact (read_cyclic q m).1.2.1 rfl

theorem support_cone (q : Surface (cut G v).edge Y fs) (r : roster fs s) :
    Supports (reduced G v fs) (v :: s) := by
  have b {i} (m : i = v ∨ Seen fs i) : i ∈ v :: s :=
    List.mem_cons.mpr (m.imp_right (r.2 _).mpr)
  exact ⟨List.nodup_cons.mpr ⟨hub_outside q r,r.1⟩,fun _ _ e =>
    ⟨b e.2.1,b e.2.2⟩⟩

theorem spokes_bound (w : Fixed.Wheel G v Y) (q : Surface (cut G v).edge Y fs)
    (r : roster fs s) : 5 ≤ (neighbors (reduced G v fs).edge s v).length := by
  have sub : [Y .p,Y .q,Y .r,Y .s,Y .t] ⊆ neighbors (reduced G v fs).edge s v := by
    intro i m
    have e := (w.rim.2 i).mp m
    exact Euler.mem_neighbors.mpr ⟨(r.2 _).mpr (spokes w q e),((wheel w q).rim.2 i).mp m⟩
  exact w.rim.1.length_le_of_subset sub

theorem disc_bound (w : Fixed.Wheel G v Y) (q : Surface (cut G v).edge Y fs)
    (r : roster fs s) : degreeSum (cut (reduced G v fs) v).edge s + 16 ≤ 6 * s.length := by
  let H := reduced G v fs
  have m := spokes_bound w q r
  have j := Euler.neighbors_length (E := H.edge) (s := s) v
  unfold H at j
  have len : 3 ≤ (v :: s).length := by rw [List.length_cons]; omega
  have eq : degreeSum H.edge s = degreeSum (cut H v).edge s := by
    apply degreeSum_congr
    intro x y a b
    exact ⟨fun e => ⟨e,fun t => hub_outside q r (t ▸ a),fun t => hub_outside q r (t ▸ b)⟩,
      fun e => e.1⟩
  unfold H at eq
  obtain ⟨_,e,u⟩ := planar_edges (wheel w q).planar (support_cone q r) len
  rw [degreeSum_cons,eq] at e
  rw [List.length_cons] at u
  omega

end Xinghan.Joint.Disc
