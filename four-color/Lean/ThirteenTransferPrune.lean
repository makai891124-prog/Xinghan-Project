import ThirteenTransferUnit

/-! 把即将并成同一条像边的两条边预先删去一条，保留被收缩的边。 -/

namespace Xinghan.Joint.Transfer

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

def prune (G : Graph V) (x y : V) : Graph V where
  edge i j := G.edge i j ∧ (i = x → ¬G.edge y j) ∧ (j = x → ¬G.edge y i)
  symm e := ⟨G.symm e.1,e.2.2,e.2.1⟩
  irr _ e := G.irr _ e.1

theorem stays (e : G.edge x y) : (prune G x y).edge x y :=
  ⟨e,fun _ => G.irr _,fun l => (G.irr y (l ▸ e)).elim⟩

theorem prune_carries (G : Graph V) (x y : V) :
    carries (prune G x y) (image G (rename x y)) (rename x y) :=
  fun i j e d => ⟨d,i,j,e.1,rfl,rfl⟩

theorem remnant (e : G.edge x y) (n : i = x)
    (h : G.edge y j) (d : rename x y i ≠ rename x y j) :
    ∃ a b, (prune G x y).edge a b ∧ rename x y a = rename x y i ∧
      rename x y b = rename x y j := by
  subst i
  have t : y ≠ x := by rintro rfl; exact G.irr _ e
  have r : j ≠ x := by rintro rfl; exact d rfl
  exact ⟨y,j,⟨h,fun p => (t p).elim,fun p => (r p).elim⟩,
    (rename_off t).trans (rename_at _ _).symm,rfl⟩

theorem prune_covers (e : G.edge x y) :
    covers (prune G x y) (image G (rename x y)) (rename x y) := by
  intro a b t
  obtain ⟨d,i,j,m,rfl,rfl⟩ := t
  by_cases q : i = x ∧ G.edge y j
  · exact remnant e q.1 q.2 d
  by_cases r : j = x ∧ G.edge y i
  · obtain ⟨u,v,p,h,k⟩ := remnant e r.1 r.2 d.symm
    exact ⟨v,u,(prune G x y).symm p,k,h⟩
  exact ⟨i,j,⟨m,fun f g => q ⟨f,g⟩,fun f g => r ⟨f,g⟩⟩,rfl,rfl⟩

end Xinghan.Joint.Transfer
