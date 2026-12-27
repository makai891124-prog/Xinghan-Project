import ThirteenTransferPrune

/-! 重合的两个端点必在被收缩的一对里，另一端只能重合于原点。 -/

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

theorem same_point (h : rename x y i = rename x y a) :
    i = a ∨ ((i = x ∧ a = y) ∨ (i = y ∧ a = x)) ∧ rename x y i = y := by
  by_cases p : i = x
  · by_cases q : a = x
    · exact .inl (p.trans q.symm)
    rw [p,rename_at,rename_off q] at h
    exact .inr ⟨.inl ⟨p,h.symm⟩,by rw [p,rename_at]⟩
  rw [rename_off p] at h
  by_cases q : a = x
  · rw [q,rename_at] at h
    exact .inr ⟨.inr ⟨h,q⟩,by rw [rename_off p,h]⟩
  rw [rename_off q] at h
  exact .inl h

theorem first_equal (m : (prune G x y).edge i j) (n : (prune G x y).edge a b)
    (d : rename x y i ≠ rename x y j) (p : rename x y i = rename x y a)
    (q : rename x y j = rename x y b) : i = a := by
  rcases same_point p with h|⟨k,h⟩
  · exact h
  have r : j = b := (same_point q).resolve_right fun g => d (h.trans g.2.symm)
  subst b
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (m.2.1 rfl n.1).elim
  exact (n.2.1 rfl m.1).elim

theorem prune_single (G : Graph V) (x y : V) :
    single (prune G x y) (rename x y) :=
  fun _ _ _ _ m n d p q => ⟨first_equal m n d p q,
    first_equal ((prune G x y).symm m) ((prune G x y).symm n) d.symm q p⟩

theorem contract (u : Supports G s) (p : atlas G fs) (e : G.edge x y) :
    ∃ ts, atlas (image G (rename x y)) ts := by
  obtain ⟨rs,t⟩ := inherited (H := prune G x y) u p (fun _ _ m => m.1)
  exact ⟨_,contract_simple t (stays e) (prune_carries _ _ _) (prune_covers e) (prune_single _ _ _)⟩

end Xinghan.Joint.Transfer
