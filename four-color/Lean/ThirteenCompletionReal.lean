import ThirteenCompletionRotate

/-! 删中心后没有可自由填色的虚位。两份分组相异，差别必在一个可见且不是五圈边界的实点上。 -/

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

theorem real_list (u : Supports G s) (g : broad G s)
    (e : ∀ i j, Support.touches ts i j ↔ (cut G v).edge i j) :
    TableCore.roster ts (s.erase v) := by
  refine ⟨u.1.erase _,fun i => ⟨?_,?_⟩⟩
  · intro n
    have d : i ≠ v := by rintro rfl; exact u.1.not_mem_erase n
    obtain ⟨j,m,q,_⟩ := g _ (List.mem_of_mem_erase n) v v
    exact Support.touched_seen ((e i j).mpr ⟨m,d,q⟩)
  rintro ⟨a,b,h⟩
  have t := (e i a).mp (BoundaryCore.cyclic_edge h)
  exact (cut_support (v := v) u).2 _ _ t |>.1

def differ (ts : List (Face V)) (Y : Seat → V) (α β : V → Color) :=
  ∃ i, Seen ts i ∧ (∀ j, Y j ≠ i) ∧ mask α i ≠ mask β i

theorem real_difference (r : TableCore.roster ts l)
    (k : Same (lanePin Y l) α β) (d : mask α ≠ mask β) :
    differ ts Y α β := by
  apply Classical.byContradiction
  intro h
  apply d
  funext i
  by_cases p : lanePin Y l i
  · rw [mask,mask,k i p]
  have n : i ∈ l := Classical.byContradiction fun t => p (.inl t)
  exact Classical.byContradiction fun e =>
    h ⟨i,(r.2 _).mp n,fun j a => p (.inr ⟨j,a⟩),e⟩

end Xinghan.Joint.Completion
