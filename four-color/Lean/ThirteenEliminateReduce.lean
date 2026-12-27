import ThirteenEliminateInteger

/-! 用整数面表扣去指定边上的净流，剩余部分在删边图上仍是整数环流。 -/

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


def difference (D : List (Edge V)) (fs : List (Face V)) :=
  D ++ (fs.flatMap sides).map Prod.swap

theorem difference_flow (D : List (Edge V)) (fs : List (Face V)) (x y : V) :
    flow (difference D fs) x y = flow D x y - flow (fs.flatMap sides) x y := by
  unfold difference flow
  rw [total_append,swap_sum _ (unit_skew _ _),Int.sub_eq_add_neg]

theorem circulationOn.reduce (m : circulationOn G D) (p : validFaces G fs)
    (eq : flow (fs.flatMap sides) x y = flow D x y) :
    circulationOn (skip G x y) (difference D fs) := by
  constructor
  · intro K
    unfold out difference
    rw [total_append,swap_sum _ (diff_skew K)]
    change out D K + -out (fs.flatMap sides) K = 0
    rw [circulation,m.1]; rfl
  intro i j g
  rw [difference_flow] at g
  refine ⟨?_,?_,?_⟩
  · by_cases b : flow D i j = 0
    · exact p.supports_flow (by omega)
    exact m.2 _ _ b
  · rintro ⟨rfl,rfl⟩
    omega
  rintro ⟨rfl,rfl⟩
  have := flow_skew D i j
  have := flow_skew (fs.flatMap sides) i j
  omega

def generated (G : Graph V) := ∀ D, circulationOn G D →
  ∃ ts, validFaces G ts ∧ ∀ a b, flow (ts.flatMap sides) a b = flow D a b

theorem generated.add_edge (xy : G.edge x y) (yz : G.edge y z) (zx : G.edge z x)
    (g : generated (skip G x y)) : generated G := by
  intro D m
  obtain ⟨ts,p,k⟩ := integer_faces xy yz zx (flow D x y)
  obtain ⟨us,q,u⟩ := g _ (m.reduce p k)
  refine ⟨ts ++ us,?_,?_⟩
  · intro i h
    rcases List.mem_append.mp h with l|l
    · exact p i l
    obtain ⟨a,b,c⟩ := q i l
    exact ⟨a.1,b.1,c.1⟩
  intro i j
  have a := u i j
  rw [difference_flow] at a
  rw [List.flatMap_append,flow,total_append]
  unfold flow at *
  omega

end Xinghan.Joint.Eliminate
