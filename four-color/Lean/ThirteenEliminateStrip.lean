import ThirteenEliminatePivot

/-! 不指定剥面次序。每步图上少一条边，表上少一张面，支撑和连通性不变。 -/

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


structure ready (G : Graph V) (s : List V) (a : V) (fs : List (Face V)) : Prop where
  finite : Supports G s
  linked : joined G s a
  real : validFaces G fs
  parts : minimalFlow fs
  once : (fs.flatMap sides).Nodup

theorem ready.drop (h : ready G s a fs) (m : 0 < flow (fs.flatMap sides) x y) :
    ready (skip G x y) s a (rest fs x y) := by
  obtain ⟨z,_,yz,zx⟩ := h.real.pivot (positive_mem m)
  exact ⟨skip_support h.finite _ _,h.linked.omit_edge (triangle_path yz zx),
    h.real.rest_ok (no_return h.once m),filter_minimal h.parts _,
    h.once.sublist (filtered_sides _ _)⟩

theorem ready.strip {G : Graph V} {fs : List (Face V)} (h : ready G s a fs)
    (C : Graph V → Prop) (base : ∀ H, Supports H s → joined H s a →
      degreeSum H.edge s + 2 ≤ 2 * s.length → C H)
    (step : ∀ (H : Graph V) x y z, H.edge x y → H.edge y z → H.edge z x →
      C (skip H x y) → C H)
    (b : degreeSum G.edge s + 2 ≤ 2 * (s.length + fs.length)) :
    C G ∧ degreeSum G.edge s + 2 = 2 * (s.length + fs.length) := by
  by_cases p : fs = []
  · subst fs
    have l := h.linked.min_edges h.finite
    simp only [List.length_nil,Nat.add_zero] at b ⊢
    exact ⟨base _ h.finite h.linked b,by omega⟩
  obtain ⟨x,y,m⟩ := open_flow h.parts p
  obtain ⟨z,xy,yz,zx⟩ := h.real.pivot (positive_mem m)
  have len := rest_length h.once (positive_mem m)
  have e := degree_drop h.finite xy
  obtain ⟨c,t⟩ := (h.drop m).strip C base step (by omega)
  exact ⟨step _ _ _ _ xy yz zx c,by omega⟩
termination_by fs.length
decreasing_by omega

end Xinghan.Joint.Eliminate
