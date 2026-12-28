import FourteenGaugeRestore

/-! 将局部积分推广到任意整数模数。只检验面表中的三角面，不额外检验分离三圈。 -/

namespace Xinghan.Joint.Gauge

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Eliminate
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum)


theorem side_hit (h : (x,y) ∈ fs.flatMap sides) : ∃ z, CyclicFace fs x y z := by
  obtain ⟨t,m,e⟩ := List.mem_flatMap.mp h
  obtain ⟨z,p⟩ := SmallControl.from_side e
  refine ⟨z,?_⟩
  rcases p with rfl|rfl|rfl
  · exact .inr (.inr m)
  · exact .inl m
  exact .inr (.inl m)

theorem tri_edges (h : validFaces G fs) (t : CyclicFace fs x y z) :
    G.edge x y ∧ G.edge y z ∧ G.edge z x := by
  rcases t with t|t|t
  · exact h _ t
  · obtain ⟨a,b,c⟩ := h _ t
    exact ⟨c,a,b⟩
  obtain ⟨a,b,c⟩ := h _ t
  exact ⟨b,c,a⟩

theorem flat.smaller (f : flat fs k W) (x y : V) : flat (rest fs x y) k W := by
  intro a b c h
  apply f
  exact h.imp (fun e => (Support.belongs.mp e).1)
    (Or.imp (fun e => (Support.belongs.mp e).1) (fun e => (Support.belongs.mp e).1))

theorem peel {G : Graph V} {fs : List (Face V)} (h : ready G s a fs)
    (b : degreeSum G.edge s + 2 ≤ 2 * (s.length + fs.length))
    (t : skew G k W) (f : flat fs k W) : primitive G k W := by
  by_cases p : fs = []
  · subst fs
    have r := h.linked.tree h.finite (by simpa using b)
    exact tree_primitive r h.finite t
  obtain ⟨x,y,m⟩ := open_flow h.parts p
  obtain ⟨z,c⟩ := side_hit (positive_mem m)
  obtain ⟨xy,yz,zx⟩ := tri_edges h.real c
  have n := rest_length h.once (positive_mem m)
  have e := degree_drop h.finite xy
  apply restore xy yz zx (f _ _ _ c) t
  exact peel (h.drop m) (by omega) (fun i j q => t i j q.1) (f.smaller x y)
termination_by fs.length
decreasing_by omega

def exact_table (G : Graph V) (fs : List (Face V)) :=
  ∀ (k : Int) (W : V → V → Int), skew G k W → flat fs k W → primitive G k W

theorem graph_eq (h : G.edge = H.edge) : G = H := by
  cases G; cases H
  cases h
  rfl

theorem on_disk (p : Completion.scene G s v Y fs) : exact_table (cut G v) fs := by
  have eq : cut G v = cut (TableCore.reduced G v fs) v := by
    have e : (cut G v).edge = (cut (TableCore.reduced G v fs) v).edge := by
      funext x y
      exact propext ((p.edges x y).symm.trans ((LiftWalk.all_edges p.wheel p.shortest).trans
        TableCore.reduced_edge.symm))
    exact graph_eq e
  rw [eq]
  have u := Disc.prepared p.wheel p.shortest p.sites
  obtain ⟨_,a,b⟩ := Disc.disc_integral p.wheel p.shortest p.sites
  exact fun _ _ t f => peel u (by omega) t f

end Xinghan.Joint.Gauge
