import ThirteenInterfaceTrace

/-! 同一物理对边若两面都属于分量，正反抵消。非零剩余必定只接单侧。 -/

namespace Xinghan.Joint.Interface

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge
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

theorem no_second (wheel : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (p : CyclicFace fs u a b) (J : V → Prop) :
    (a,b) ∉ belt fs J (fun i => i ≠ u) := by
  intro n
  obtain ⟨z,r,_,g,_⟩ := mem_belt.mp n
  exact g (one_third wheel m r p)

theorem trace_one (wheel : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs)
    (h : 0 < flow (Interface.trace fs J) a b) :
    flow (Interface.trace fs J) a b = 1 ∧ (b,a) ∉ Interface.trace fs J := by
  obtain ⟨u,p,g,_,l,r⟩ := mem_belt.mp (positive_mem h)
  have d := trace_part fs g l r
  rw [positive_face wheel m p] at d
  have t := no_second wheel m p J
  have s := one_way t
  have e := flow_skew (belt fs J (fun i => i ≠ u)) b a
  refine ⟨by omega,?_⟩
  intro n
  obtain ⟨z,q,j,_,_,_⟩ := mem_belt.mp n
  have f : z ≠ u := fun y => no_reverse m (rim_clean wheel) p (y ▸ q)
  have w := forward_pos (mem_belt.mpr ⟨z,q,j,f,r,l⟩) t
  omega

theorem exposed (wheel : Fixed.Wheel G v Y) (m : Surgery.minimum (cut G v) Y fs) :
    0 < flow (Interface.trace fs J) a b ↔
      ((a,b) ∈ Interface.trace fs J ∧ (b,a) ∉ Interface.trace fs J) := by
  exact ⟨fun p => ⟨positive_mem p,(trace_one wheel m p).2⟩,fun p => forward_pos p.1 p.2⟩
end Xinghan.Joint.Interface
