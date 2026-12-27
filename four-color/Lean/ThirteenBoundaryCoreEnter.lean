import ThirteenBoundaryCoreAngle

/-! 非圈顶点至少有三名不同的表内邻点，其中至少一名不在指定的两点中。 -/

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


theorem third_point (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (patch : Patch fs Y z N) (x y : V) :
    ∃ d, N d ∧ d ≠ x ∧ d ≠ y := by
  obtain ⟨a,b,na,nb,p⟩ := patch.angle
  obtain ⟨c,cb,h⟩ := opposite_third w q (cyclic_next (cyclic_next p)) (patch.inside _ na)
  have l := (read_cyclic q.1 p).2.1
  have r := (read_cyclic q.1 h).1
  have ab : a ≠ b := by rintro rfl; exact (cut G v).irr _ l
  have ca : c ≠ a := by rintro rfl; exact (cut G v).irr _ r
  by_cases t : a ≠ x ∧ a ≠ y
  · exact ⟨_,na,t⟩
  by_cases u : b ≠ x ∧ b ≠ y
  · exact ⟨_,nb,u⟩
  exact ⟨_,patch.grow na (.inl (cyclic_next h)),by grind only⟩

def beyond (N : V → Prop) (z x : V) := x ≠ z ∧ ¬N x

theorem enter (p : Walk G.edge (avoid3 z x y) w d)
    (r : beyond N z w) (t : N d) :
    ∃ i, N i ∧ i ≠ x ∧ i ≠ y ∧ arm G (beyond N z) i w := by
  suffices h : Walk G.edge (beyond N z) w d ∨
      ∃ i, N i ∧ i ≠ x ∧ i ≠ y ∧ arm G (beyond N z) i w from
    h.resolve_left fun k => k.ends.2 t
  clear t
  induction p with
  | start => exact .inl (.start r)
  | @step a b _ e m ih =>
    rcases ih with h|h
    · by_cases t : N b
      · exact .inr ⟨b,t,m.2.1,m.2.2,a,G.symm (undirect e),h⟩
      exact .inl (h.step e ⟨m.1,t⟩)
    exact .inr h

end Xinghan.Joint.BoundaryCore
