import ThirteenTransferResult

/-! 一行检验只取决于它在单位边上有响应的那部分图。逐条消去其余实边。 -/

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

theorem restrict_zero {G : Graph V} (u : Supports G s) (p : valid G f)
    (inc : ∀ i j, H.edge i j → G.edge i j)
    (none : ∀ i j, G.edge i j → ¬H.edge i j → f (unitEdge i j) = 0) :
    valid H f := by
  by_cases k : ∀ i j, G.edge i j → H.edge i j
  · exact enlarge k p
  have diff : ∃ i j, G.edge i j ∧ ¬H.edge i j := by
    apply Classical.byContradiction
    intro t
    exact k fun i j e => Classical.byContradiction fun n => t ⟨i,j,e,n⟩
  obtain ⟨x,y,m,n⟩ := diff
  have sub : ∀ i j, H.edge i j → (skip G x y).edge i j := by
    intro i j e
    exact ⟨inc _ _ e,by rintro ⟨rfl,rfl⟩; contradiction,
      by rintro ⟨rfl,rfl⟩; exact n (H.symm e)⟩
  exact restrict_zero (Eliminate.skip_support u x y) (independent p m (none _ _ m n))
    sub (fun i j e => none i j e.1)
termination_by degreeSum G.edge s
decreasing_by
  have := degree_drop u m
  omega

theorem backwards (v : valid G f) (x y : V) : f (unitEdge y x) = -f (unitEdge x y) := by
  let z := fun _ : V => (0 : Int)
  have t : unitEdge y x = shift (delta z) (unitEdge x y) (-1) := by
    funext i j
    simp only [unitEdge,shift,delta,z,Int.neg_mul,Int.one_mul,and_comm (a := i = y) (b := j = x),
      and_comm (a := j = y) (b := i = x)]
    omega
  rw [t,v.lin,v.zero,Int.neg_mul,Int.one_mul,Int.zero_add]

def active (f : functional V) := ∃ a b, f (unitEdge a b) ≠ 0

def traceGraph (G : Graph V) (f : functional V) : Graph V where
  edge a b := G.edge a b ∧ f (unitEdge a b) ≠ 0 ∧ f (unitEdge b a) ≠ 0
  symm e := ⟨G.symm e.1,e.2.2,e.2.1⟩
  irr _ e := G.irr _ e.1

theorem trace_edge (p : valid G f) (n : f (unitEdge x y) ≠ 0) :
    (traceGraph G f).edge x y := by
  exact ⟨Classical.byContradiction fun e => n (absent p e),n,by rw [backwards p]; omega⟩

theorem smaller_graph (u : Supports G s) (p : valid G f) : valid (traceGraph G f) f :=
  restrict_zero u p (fun _ _ e => e.1)
    (fun _ _ _ k => Classical.byContradiction fun n => k (trace_edge p n))

end Xinghan.Joint.Rank
