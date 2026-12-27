import ThirteenOmitResult

/-! 把收缩图的反对称边读数拉回原图。被收缩的边读零，因而势在两个端点上必须相同。 -/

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

def covers (G H : Graph V) (π : V → V) :=
  ∀ a b, H.edge a b → ∃ i j, G.edge i j ∧ π i = a ∧ π j = b

def single (G : Graph V) (π : V → V) :=
  ∀ i j a b, G.edge i j → G.edge a b → π i ≠ π j →
    π i = π a → π j = π b → i = a ∧ j = b

def pull (π : V → V) (W : fieldOf V) : fieldOf V := fun i j => W (π i) (π j)
def send (π : V → V) (f : functional V) : functional V := fun W => f (pull π W)

theorem pull_skew (π : V → V) (p : skew W) : skew (pull π W) :=
  fun _ _ => p _ _

theorem send_ok (c : carries G H π) (m : valid G f) : valid H (send π f) := by
  constructor
  · intro W T n
    exact m.lin (pull π W) (pull π T) n
  · intro ψ
    exact m.zero (ψ ∘ π)
  intro W T p q k
  apply m.on (pull_skew π p) (pull_skew π q)
  intro i j e
  by_cases t : π i = π j
  · unfold pull
    rw [t,p.diag,q.diag]
  exact k _ _ (c i j e t)

theorem descends (c : covers G H (rename x y)) (e : G.edge x y) (p : skew W)
    (h : Integrates G.edge (pull (rename x y) W)) : Integrates H.edge W := by
  obtain ⟨ψ,m⟩ := h
  have d : y ≠ x := by rintro rfl; exact G.irr _ e
  have t := m _ _ e
  rw [pull,rename_at,rename_off d,p.diag] at t
  have same (i : V) : ψ (rename x y i) = ψ i := by
    by_cases q : i = x
    · rw [q,rename_at]
      omega
    rw [rename_off q]
  refine ⟨ψ,?_⟩
  intro a b k
  obtain ⟨i,j,n,rfl,rfl⟩ := c _ _ k
  rw [same,same]
  exact m _ _ n

end Xinghan.Joint.Transfer
