import ThirteenEliminateEqual

/-! 任意整数环流和三角形生成闭走条件之间的接口。闭走可以回退和重复。 -/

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


theorem travel_uses (p : Travel G.edge x y E) : ∀ a b, (a,b) ∈ E → G.edge a b := by
  induction p with
  | here => simp
  | next e _ ih =>
    intro a b m
    rcases List.mem_cons.mp m with g|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact e
    exact ih _ _ h

theorem closed_walk (p : Travel G.edge a a E) : circulationOn G E := by
  constructor
  · intro K
    have h := p.telescopes (ψ := fun i => -unitOf (K i)) (W := diff K)
      (fun _ _ _ => by unfold diff; omega)
    rw [Int.sub_self] at h
    exact h
  intro x y n
  exact (net_mem n).elim (travel_uses p x y) (fun k => G.symm (travel_uses p _ _ k))

theorem generated.span (t : generated G) : TriangleSpan G.edge := by
  intro a E walk
  obtain ⟨ts,h,m⟩ := t _ (closed_walk walk)
  have z : noLoops E := by
    rintro x y b rfl
    exact G.irr _ (travel_uses walk _ _ b)
  obtain ⟨l,r,u⟩ := opposite_zeros (no_loop_faces h) z m
  exact ⟨ts,l,r,h,u⟩

end Xinghan.Joint.Eliminate
