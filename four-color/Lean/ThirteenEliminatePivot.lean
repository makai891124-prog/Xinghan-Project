import ThirteenEliminateRest

/-! 被剥掉的边总可沿原三角形的另外两条边绕行。余下每张面仍在删边后的图中。 -/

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


def validFaces (G : Graph V) (fs : List (Face V)) := ∀ i ∈ fs, realFace G i

theorem validFaces.pivot (ok : validFaces G fs) (m : (x,y) ∈ fs.flatMap sides) :
    ∃ z, G.edge x y ∧ G.edge y z ∧ G.edge z x := by
  obtain ⟨t,h,k⟩ := List.mem_flatMap.mp m
  obtain ⟨z,r⟩ := from_side k
  refine ⟨z,?_⟩
  rcases r with rfl|rfl|rfl
  · obtain ⟨a,b,c⟩ := ok _ h
    exact ⟨b,c,a⟩
  · exact ok _ h
  obtain ⟨a,b,c⟩ := ok _ h
  exact ⟨c,a,b⟩

theorem validFaces.rest_ok (ok : validFaces G fs) (n : (y,x) ∉ fs.flatMap sides) :
    validFaces (skip G x y) (rest fs x y) := by
  intro t h
  have l := rest_missing n t h
  have lift (a b : V) (e : G.edge a b) (m : (a,b) ∈ sides t) :
      (skip G x y).edge a b := by
    refine ⟨e,?_,?_⟩
    · rintro ⟨rfl,rfl⟩
      exact l (.inl m)
    rintro ⟨rfl,rfl⟩
    exact l (.inr m)
  obtain ⟨d,e,f⟩ := ok t (belongs.mp h).1
  exact ⟨lift _ _ d (by simp [sides]),lift _ _ e (by simp [sides]),lift _ _ f (by simp [sides])⟩

theorem triangle_path (yz : G.edge y z) (zx : G.edge z x) :
    Walk (skip G x y).edge (fun _ => True) x y := by
  have l : z ≠ y := by rintro rfl; exact G.irr _ yz
  have n : z ≠ x := by rintro rfl; exact G.irr _ zx
  exact .step (.step (.start trivial) (.inr ⟨zx,fun h => n h.1,fun h => l h.1⟩) trivial)
    (.inr ⟨yz,fun h => l h.2,fun h => n h.2⟩) trivial

end Xinghan.Joint.Eliminate
