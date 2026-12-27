import ThirteenSmallControlPair

/-! 端点和第三点都来自同一张表，记录一个邻边对应的三种读法。 -/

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


theorem adjacent_table (m : touches fs x y) (q : Surface G.edge Y fs) : G.edge x y := by
  obtain ⟨_,r,n⟩ := m
  exact used_real q.1 r n

theorem cyclic_edge (m : CyclicFace fs x y z) : touches fs x y := by
  rcases m with h|h|h <;> exact ⟨_,h,.inl (by simp [sides])⟩

theorem swap_read : registered fs x z y ↔ registered fs z x y := by
  unfold registered CyclicFace
  grind only

theorem entry (m : registered fs x z y) : touches fs z x := by
  rcases m with h|h
  · exact touched_flip (cyclic_edge h)
  exact cyclic_edge (cyclic_next (cyclic_next h))

theorem travel (q : Surface G.edge Y fs) (m : registered fs x z y) : G.edge x y :=
  (m.at_corner q).2.1 |> G.symm

theorem off_border (p : ∀ i, Y i ≠ z) (a : V) : ¬outer Y z a := by
  simp only [outer,border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  have := p .p
  have := p .q
  have := p .r
  have := p .s
  have := p .t
  grind only

end Xinghan.Joint.BoundaryCore
