import ThirteenBoundaryCoreDoor

/-! 外圈在同一点至多经过两个不同邻点。若这两点被分开，穿出邻点表的净量绝对值为一。 -/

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


theorem outer_two (w : Fixed.Wheel G v Y) (h : outer Y z x) (l : outer Y z y)
    (ne : x ≠ y) (p : outer Y z a) : a = x ∨ a = y := by
  have nd := w.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false] at nd
  simp only [outer,border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at h l p
  grind only

theorem separated_flow (w : Fixed.Wheel G v Y) (m : Surface (cut G v).edge Y fs)
    (u : outer Y z x) (t : outer Y z y) (h : A x) (n : ¬A y) :
    out (linkTable fs z) A ≠ 0 := by
  have ne : x ≠ y := fun e => n (e ▸ h)
  have read {i : V} (k : outer Y z i) : A i ↔ i = x := by
    have := outer_two w u t ne k
    grind only
  have eq : out (linkTable fs z) A = flow (border Y) z x := by
    rw [gate_sum m]
    change total (border Y) (fun a b => gate z A (a,b)) = _
    apply total_on
    intro a b e
    have r : a = z → (A b ↔ b = x) := fun p => read (.inl (p ▸ e))
    have s : b = z → (A a ↔ a = x) := fun p => read (.inr (p ▸ e))
    simp only [gate,unitEdge,unitOf]
    grind only
  rw [eq]
  rcases u with r|r
  · rw [rim_once w r]
    omega
  have := flow_skew (border Y) z x
  have := rim_once w r
  omega

end Xinghan.Joint.BoundaryCore
