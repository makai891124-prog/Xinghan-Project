import ThirteenCompletionScene

/-! 禁子式表述的四色目标，严格等价于有同表五个起读位置、每个位置至少三种真实内部分组的五轮出口。 -/

namespace Xinghan.Joint.Completion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)
open Xinghan.Joint.Omit
variable {π : V → V}
open Xinghan.Joint.Transfer
open Xinghan.Joint.Rank (triangle_free edge_bounds)
open Xinghan.Joint.Obstruction
open Xinghan.Joint.FillRim (critical_resilient automatic_geometry)
open Xinghan.Boundary (Colorable Proper Color)
open Xinghan.Shadow (Ink Seat)
open Xinghan.Flux (Surface)

open Xinghan.Fixed (pos lanePin)
open Xinghan.BitFiber (mask Same)
variable {Y : Seat → V} {α β γ : V → Color} {ts : List (Face V)}

theorem reduce (u : Supports G s) (pl : Planar G) (bad : ¬Colorable G.edge) :
    ∃ (H : Graph V) (l : List V) (v : V) (Y : Seat → V) (ts : List (Face V)), l.length ≤ s.length ∧
      Critical H l ∧ scene H l v Y ts ∧ ¬DoubleUse H v := by
  obtain ⟨H,l,n,h,r,t⟩ := complete u pl bad
  obtain ⟨v,Y,ts,w,q,p,k,e⟩ := automatic_geometry h r t
  exact ⟨H,l,v,Y,ts,n,h,build h t w q p k e,h.no_double w.rim (by simp)⟩

def exit_problem := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (ts : List (Face V)), scene G s v Y ts → DoubleUse G v

theorem four_iff_exit : FourColor ↔ exit_problem := by
  constructor
  · intro h V G s v Y ts p
    exact (double_iff p.wheel.rim rfl).mpr (h V G s p.wheel.planar p.supp)
  intro h V G s pl u
  apply Classical.byContradiction
  intro no
  obtain ⟨H,l,v,Y,ts,_,_,p,n⟩ := reduce u pl no
  exact n (h V H l v Y ts p)

end Xinghan.Joint.Completion
