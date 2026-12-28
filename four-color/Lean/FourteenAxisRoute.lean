import FourteenAxisOuter

/-! 只准读两种方向。可沿同一条边掉头，或在真实三角面内换到另一条边。 -/

namespace Xinghan.Joint.Axis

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Boundary (exchange exchange_twice)
variable {i j : Seat} {α β : Int}

inductive tie (fs : List (Face V)) : Edge V → Edge V → Prop where
  | reverse (x y : V) : tie fs (x,y) (y,x)
  | corner {x y z : V} : CyclicFace fs x y z → tie fs (x,y) (x,z)

def selected (α β : Int) (k : Int) := k = α ∨ k = β

def val (U : V → V → Int) (e : Edge V) := U e.1 e.2

def route (fs : List (Face V)) (U : V → V → Int) (α β : Int) (e f : Edge V) :=
  Walk (tie fs) (fun d => selected α β (val U d)) e f

noncomputable def act (fs : List (Face V)) (U : V → V → Int) (α β : Int) (e f : Edge V) :=
  if route fs U α β e f then exchange α β (val U f) else val U f

noncomputable def swap (fs : List (Face V)) (U : V → V → Int) (α β : Int) (e : Edge V) :=
  fun x y => act fs U α β e (x,y)

theorem stable (p : ¬route fs U α β e f) :
    act fs U α β e f = val U f := by simp [act,p]

theorem moved {g : Edge V} (t : route fs U α β e f) (d : Adj (tie fs) f g) :
    act fs U α β e g = exchange α β (val U g) := by
  by_cases h : selected α β (val U g)
  · have s : route fs U α β e g := .step t d h
    simp [act,s]
  have u : ¬route fs U α β e g := fun k => h k.ends
  rw [stable u]
  unfold selected at h
  unfold Boundary.exchange
  grind only

theorem on_pair {g : Edge V} {e : Edge V} (d : Adj (tie fs) f g) :
    act fs U α β e f = act fs U α β e g ↔ val U f = val U g := by
  have a (x y : Int) : exchange α β x = exchange α β y ↔ x = y := by
    constructor
    · intro u
      rw [← exchange_twice α β x,u,exchange_twice]
    exact fun h => congrArg (exchange α β) h
  by_cases p : route fs U α β e f
  · rw [moved p d,act,ite_eq_left p,a]
  by_cases q : route fs U α β e g
  · rw [moved q d.symm,act,ite_eq_left q,a]
  rw [stable p,stable q]

end Xinghan.Joint.Axis
