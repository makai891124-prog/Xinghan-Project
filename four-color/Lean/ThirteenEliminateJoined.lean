import ThirteenTableCoreResult

/-! 任何有根连通支撑至少有点数减一条边。删去仍有替代路的边时，连通性保留。 -/

namespace Xinghan.Joint.Eliminate

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore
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


def joined (G : Graph V) (s : List V) (a : V) :=
  a ∈ s ∧ ∀ i ∈ s, Walk G.edge (fun _ => True) a i

theorem joined.min_edges (h : joined G s a) (sup : Supports G s) :
    2 * s.length ≤ degreeSum G.edge s + 2 := by
  have all : Crossing.rooted G (fun _ => True) s [a] :=
    fun i k _ => ⟨a,List.mem_cons_self,h.2 i k⟩
  have p : piece s (fun _ => True) = s := by simp [piece]
  have u := grow_score sup all (List.Subset.refl _) (by simp)
    (by rw [p]; simp [h.1])
  rw [p,List.length_cons,List.length_nil] at u
  omega

theorem detour (r : Walk (skip G x y).edge (fun _ => True) x y)
    (p : Walk G.edge (fun _ => True) a b) : Walk (skip G x y).edge (fun _ => True) a b := by
  induction p with
  | start => exact .start trivial
  | @step i j _ e _ ih =>
    by_cases t : i = x ∧ j = y
    · obtain ⟨rfl,rfl⟩ := t
      exact ih.append r
    by_cases u : i = y ∧ j = x
    · obtain ⟨rfl,rfl⟩ := u
      exact ih.append (reverse_walk r)
    exact ih.step (.inl ⟨undirect e,t,u⟩) trivial

theorem joined.omit_edge (h : joined G s a)
    (r : Walk (skip G x y).edge (fun _ => True) x y) :
    joined (skip G x y) s a := ⟨h.1,fun _ m => detour r (h.2 _ m)⟩

theorem skip_support (sup : Supports G s) (x y : V) : Supports (skip G x y) s :=
  ⟨sup.1,fun _ _ e => sup.2 _ _ e.1⟩

end Xinghan.Joint.Eliminate
