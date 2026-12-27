import ThirteenEliminateSpan

/-! 用有向边记录度数和，无重复支撑中的每个方向只记一次。 -/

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


noncomputable def arcs (G : Graph V) (s l : List V) :=
  l.flatMap fun i => (neighbors G.edge s i).map (Prod.mk i)

theorem arcs_mem : (x,y) ∈ arcs G s l ↔ x ∈ l ∧ y ∈ s ∧ G.edge x y := by
  simp only [arcs,List.mem_flatMap,List.mem_map,Euler.mem_neighbors,Prod.mk.injEq]
  grind only

theorem arcs_once (nd : s.Nodup) (nl : l.Nodup) : (arcs G s l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    have k := List.nodup_cons.mp nl
    rw [arcs,List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_,ih k.2,?_⟩
    · exact (Euler.neighbors_nodup (E := G.edge) nd x).map (Prod.mk x) (fun _ _ n e => n (Prod.mk.inj e).2)
    rintro i t j m rfl
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp t
    exact k.1 (arcs_mem.mp m).1

theorem arcs_count (G : Graph V) (s l : List V) :
    (arcs G s l).length = (l.map fun i => (neighbors G.edge s i).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold arcs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.map_cons,List.sum_cons]

end Xinghan.Joint.Disc
