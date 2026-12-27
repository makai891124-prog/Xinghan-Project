import ThirteenObstructionResult

/-! 临界图每点至少五邻。补一条真正的缺边，支撑不动，度数和恰增二。 -/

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

theorem enough (h : Critical G s) (pl : Planar G) : broad G s := by
  intro x m a b
  have r : Rim G x (neighbors G.edge s x) :=
    ⟨Euler.neighbors_nodup h.supp.1 _,fun i =>
      mem_neighbors.trans ⟨And.right,fun v => ⟨(h.supp.2 _ _ v).2,v⟩⟩⟩
  have z := h.min_five (pl _ (selfMinor G)).1 m r
  apply Classical.byContradiction
  intro n
  have sub : neighbors G.edge s x ⊆ [a,b] := by
    intro i l
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    by_cases k : i = a
    · exact .inl k
    exact .inr (Classical.byContradiction fun u => n ⟨i,(r.2 i).mp l,k,u⟩)
  have g := r.1.length_le_of_subset sub
  simp only [List.length_cons,List.length_nil] at g
  omega

theorem plus_two (u : Supports G s) (m : x ∈ s) (n : y ∈ s)
    (d : x ≠ y) (e : ¬G.edge x y) :
    degreeSum (addEdge G x y).edge s = degreeSum G.edge s + 2 := by
  have edge : (addEdge G x y).edge x y := .inr ⟨d,.inl rfl,.inr rfl⟩
  rw [degree_drop (add_support u m n) edge]
  congr 1
  apply degreeSum_congr
  intro a b _ _
  constructor
  · rintro ⟨h,l,r⟩
    rcases h with t|t
    · exact t
    grind only
  intro t
  exact ⟨.inl t,by rintro ⟨rfl,rfl⟩; contradiction,
    by rintro ⟨rfl,rfl⟩; exact e (G.symm t)⟩

theorem add_bad (t : ¬Colorable G.edge) (x y : V) : ¬Colorable (addEdge G x y).edge :=
  fun ⟨f,k⟩ => t ⟨f,fun i j e => k i j (.inl e)⟩

end Xinghan.Joint.Completion
