import ThirteenLinkageReaches

/-! 五圈中每一点只有两个边界邻点，故同一标记的通量沿相邻席传下去。 -/

namespace Xinghan.Joint.Linkage

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support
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


variable {D₀ : Face V → Prop} {t r : Face V}

theorem rim_pair (w : Fixed.Wheel G v Y)
    (a : outer Y x y) (b : outer Y x z) (c : outer Y x u) (n : z ≠ y) :
    u = y ∨ u = z := by
  have := w.rim.1
  simp only [outer,border,List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at *
  grind only

theorem on_rim (m : Surface G.edge Y fs) (n : flow (fs.flatMap sides) x y ≠ 0) : outer Y x y := by
  unfold flow at n
  rw [side_sum m (unit_skew x y)] at n
  exact net_mem (E := border Y) (a := x) (b := y) n

theorem coherent.both (q : coherent fs A D₀) (w : Fixed.Wheel G v Y)
    (m : Surface (cut G v).edge Y fs) (a : A x) (p : reaches fs D₀ x) (r : outer Y x y) :
    flow ((Support.take fs D₀).flatMap sides) x y ≠ 0 := by
  obtain ⟨i,g⟩ := p
  obtain ⟨j,n,h⟩ := reaches.another g
  rcases rim_pair w (on_rim m (q.hit a g)) (on_rim m (q.hit a h)) r n with l|l
  · exact l.symm ▸ g
  exact l.symm ▸ h

theorem coherent.follow (q : coherent fs A D₀) (w : Fixed.Wheel G v Y)
    (m : Surface (cut G v).edge Y fs) (p : reaches fs D₀ x) (e : Walk (outer Y) A x y) :
    reaches fs D₀ y := by
  induction e with
  | start => exact p
  | @step i j h b _ ih =>
    have t : outer Y i j := b.elim id (fun g => Or.symm g)
    have := q.both w m h.ends ih t
    refine ⟨i,?_⟩
    have := flow_skew ((Support.take fs D₀).flatMap sides) j i
    omega

end Xinghan.Joint.Linkage
