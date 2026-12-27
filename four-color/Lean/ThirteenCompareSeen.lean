import ThirteenCompareTrace

/-! 把标记收缩到一个顶点。它在最短表上出现，就必须在每张原表上出现。两张最短表的完整可见顶点集一致。 -/

namespace Xinghan.Joint.Compare

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed FaceWeight Calibration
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

variable {t t' : Face V} {π : V → V}

variable {cost : Face V → Int} {ts : List (Face V)}

variable {P : Prop} {base : V}

theorem single_trace (m : Surface G.edge Y fs) :
    Seen fs a ↔ 0 < (Interface.trace fs (fun i => i = a)).length := by
  rw [List.length_pos_iff]
  constructor
  · rintro ⟨b,c,g⟩
    obtain ⟨x,_,y⟩ := read_cyclic m g
    have p : b ≠ a := by rintro rfl; exact G.irr _ x
    have k : c ≠ a := by rintro rfl; exact G.irr _ y
    have d : (b,c) ∈ Interface.trace fs (fun i => i = a) :=
      mem_belt.mpr ⟨a,g,rfl,trivial,p,k⟩
    exact List.ne_nil_of_mem d
  intro n
  obtain ⟨⟨b,c⟩,h⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨z,g,rfl,_⟩ := mem_belt.mp h
  exact ⟨_,_,g⟩

theorem seen_min (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (m : Surface (cut G v).edge Y ts) (h : Seen fs a) : Seen ts a :=
  (single_trace m).mpr (Nat.lt_of_lt_of_le ((single_trace q.1).mp h) (trace_min w q m _))

theorem seen_unique (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (r : Surgery.minimum (cut G v) Y ts) : Seen fs = Seen ts :=
  funext fun _ => propext ⟨seen_min w q r.1,seen_min w r q.1⟩

theorem trace_unique (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (r : Surgery.minimum (cut G v) Y ts) (J : V → Prop) :
    (Interface.trace fs J).length = (Interface.trace ts J).length :=
  Nat.le_antisymm (trace_min w q r.1 J) (trace_min w r q.1 J)

end Xinghan.Joint.Compare
