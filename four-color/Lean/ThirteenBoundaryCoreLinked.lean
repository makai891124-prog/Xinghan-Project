import ThirteenBoundaryCoreRim

/-! 用沿邻点表可达的定义取出一整段。不预设所有邻点在同一条链上。 -/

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


def linked (fs : List (Face V)) (z a b : V) :=
  Walk (fun i j => registered fs i z j) (touches fs z) a b

theorem linked.extend (h : linked fs z a x) (e : registered fs x z y) :
    linked fs z a y := h.step (.inl e) (entry (turn e))

theorem linked.cross (h : linked fs z a x) (k : linked fs z a y)
    (m : A x) (n : ¬A y) : ∃ i j, A i ∧ ¬A j ∧ registered fs i z j := by
  have p := (reverse_walk h).append k
  clear h k
  induction p with
  | start => exact (n m).elim
  | @step i j _ e _ ih =>
    by_cases g : A i
    · exact ⟨i,j,g,n,e.elim id turn⟩
    exact ih g

theorem linked.patch (m : touches fs z a) (h : A a)
    (closed : ∀ i j, A i → registered fs i z j → A j)
    (away : ∀ i, A i → ¬outer Y z i) :
    Patch fs Y z (linked fs z a) ∧ ∀ i, linked fs z a i → A i := by
  have sub (i) (p : linked fs z a i) : A i := by
    induction p with
    | start => exact h
    | step _ e _ ih => exact closed _ _ ih (e.elim id turn)
  refine ⟨⟨⟨a,.start m⟩,fun _ p => p.ends,linked.extend,fun i k => away i (sub i k),?_⟩,sub⟩
  rintro K ⟨x,p,u⟩ ⟨y,r,v⟩
  exact linked.cross p r u v

end Xinghan.Joint.BoundaryCore
