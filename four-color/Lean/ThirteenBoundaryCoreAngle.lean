import ThirteenBoundaryCoreHub

/-! 沿三角面闭合且不遇外圈边的部分，必有一个定向角。 -/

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


theorem directed_of_side (p : (z,x) ∈ fs.flatMap sides) :
    ∃ y, CyclicFace fs z x y := by
  obtain ⟨⟨a,b,c⟩,h,m⟩ := List.mem_flatMap.mp p
  simp only [sides,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,.inl h⟩
  · exact ⟨_,.inr (.inr h)⟩
  exact ⟨_,.inr (.inl h)⟩

theorem Patch.angle (p : Patch fs Y z N) :
    ∃ a b, N a ∧ N b ∧ CyclicFace fs z a b := by
  obtain ⟨x,h⟩ := p.some
  obtain ⟨t,r,k|k⟩ := p.part x h
  · obtain ⟨y,g⟩ := directed_of_side (List.mem_flatMap.mpr ⟨_,r,k⟩)
    exact ⟨_,_,h,p.grow h (.inr (cyclic_next g)),g⟩
  obtain ⟨y,g⟩ := directed_of_side (List.mem_flatMap.mpr ⟨_,r,k⟩)
  exact ⟨_,_,p.grow h (.inl g),h,cyclic_next g⟩

end Xinghan.Joint.BoundaryCore
