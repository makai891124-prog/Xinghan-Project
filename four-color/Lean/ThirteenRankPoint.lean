import ThirteenRankLower

/-! 行内不能有孤立的端点。某一点若只对一条边有反应，该单位边就等于这个点的势差。 -/

namespace Xinghan.Joint.Rank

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

theorem another (u : Supports G s) (p : valid G f) (q : (traceGraph G f).edge x y) :
    ∃ z, (traceGraph G f).edge x z ∧ z ≠ y := by
  apply Classical.byContradiction
  intro bad
  have only (i) (e : (traceGraph G f).edge x i) : i = y :=
    Classical.byContradiction fun n => bad ⟨i,e,n⟩
  apply q.2.1
  apply (smaller_graph u p).clear (unit_skew _ _)
  let ψ := fun i => if i = x then (-1 : Int) else 0
  have xy : y ≠ x := by rintro rfl; exact G.irr _ q.1
  refine ⟨ψ,?_⟩
  intro a b m
  by_cases i : a = x
  · subst a
    rw [only b m]
    simp [unitEdge,unitOf,ψ,xy]
  by_cases j : b = x
  · subst b
    rw [only a ((traceGraph G f).symm m)]
    simp [unitEdge,unitOf,ψ,xy]
  simp [unitEdge,unitOf,ψ,i,j]

noncomputable def point_cost (G : Graph V) (s : List V) (f : functional V) (x : V) :=
  mass (neighbors G.edge s x) (fun i => (f (unitEdge x i)).natAbs)

theorem at_point (u : Supports G s) (p : valid G f) (q : (traceGraph G f).edge x y) :
    2 ≤ point_cost G s f x := by
  obtain ⟨z,m,d⟩ := another u p q
  have a := mem_neighbors.mpr (And.intro (u.2 _ _ q.1).2 q.1)
  have b := mem_neighbors.mpr (And.intro (u.2 _ _ m.1).2 m.1)
  have w := mass_pair (f := fun i => (f (unitEdge x i)).natAbs) b a d
  have e := q.2.1
  have h := m.2.1
  unfold point_cost
  omega

end Xinghan.Joint.Rank
