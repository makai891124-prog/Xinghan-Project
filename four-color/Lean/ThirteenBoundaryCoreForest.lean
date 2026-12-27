import ThirteenBoundaryCoreAround

/-! 三点少一边时，所剩边只经过同一中心，没有替代路径。 -/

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


theorem leaf_start (p : Walk G.edge A x y) (n : x ≠ y) :
    ∃ a, G.edge x a ∧ A a := by
  induction p with
  | start => exact (n rfl).elim
  | @step u v _ e t ih =>
    by_cases l : x = u
    · exact ⟨v,l ▸ undirect e,t⟩
    exact ih l

theorem star_forest (mid : ∀ a b, G.edge a b → A a → A b → a = z ∨ b = z) :
    forest G A := by
  intro x y e i j m
  have ne : x ≠ y := by rintro rfl; exact G.irr _ e
  rcases mid x y e i j with h|h
  · obtain ⟨a,u,k⟩ := leaf_start (reverse_walk m) ne.symm
    exact u.2.2 ⟨rfl,((mid y a u.1 j k).resolve_left (by grind only)).trans h.symm⟩
  obtain ⟨a,u,k⟩ := leaf_start m ne
  exact u.2.1 ⟨rfl,((mid x a u.1 i k).resolve_left (by grind only)).trans h.symm⟩

theorem forest_if_missing (xy : ¬G.edge x y) :
    forest G (fun i => ¬avoid3 z x y i) := by
  apply star_forest (z := z)
  intro i j e a b
  have yx : ¬G.edge y x := fun p => xy (G.symm p)
  have := G.irr x
  have := G.irr y
  unfold avoid3 at *
  grind only

end Xinghan.Joint.BoundaryCore
