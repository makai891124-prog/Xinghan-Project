import FourteenRootStripResult

/-! 沿跨根实边走。读数零可双向走，读数一必须有一对同号三角面，而且必须沿指定方向走。 -/

namespace Xinghan.Joint.Directed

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
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
open Xinghan.Joint.CutPath
open Xinghan.Joint.HiddenAxis
open Xinghan.Joint.Hinge (diamond)
open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
variable {L M N : V → Prop}
open Xinghan.Joint.RootAxis
open Xinghan.Joint.Hinge (low high coupled two_levels)
open Xinghan.Joint.RootStrip
variable {H₁ : V → V → Prop}

open Xinghan.Joint.Area

def directed (fs : List (Face V)) (U : V → V → Int) (p : V → Int) (x y : V) :=
  U x y = 1 ∧ ∃ z w, CyclicFace fs x y z ∧ CyclicFace fs y x w ∧ z ≠ w ∧
    Axis.read U x y z = Axis.read U y x w ∧ Axis.read U x y z * (p y - p x) = 1

def link (G : Graph V) (fs : List (Face V)) (U : V → V → Int) (p : V → Int) (x y : V) :=
  G.edge x y ∧ (U x y = 0 ∨ directed fs U p x y)

inductive path (R : V → V → Prop) (x : V) : V → Prop
  | start : path R x x
  | step {i j : V} (r : path R x i) (t : R i j) : path R x j

theorem one_way (m : Completion.scene G s v Y fs)
    (d : layout (cut G v) fs A U) (k : coupled (cut G v) U p q)
    (t : Hinge.pure fs A U) (r : diamond fs U p q x y z w)
    (h : q x = 1) (u : q y = 0) :
    link (cut G v) fs U p x y := by
  have e := (tri_edges m.shortest.1.1 r.left).1
  refine ⟨e,.inr ⟨r.hidden,z,w,r.left,r.right,r.apart,r.same,?_⟩⟩
  have a := Hinge.area_sign m d k r.left (t _ _ _ r.left r.hidden) r.hidden
  rw [r.first,u,h] at a
  grind only

theorem diamond_rev (m : Completion.scene G s v Y fs)
    (d : layout (cut G v) fs A U) (r : diamond fs U p q x y z w) :
    diamond fs U p q y x w z :=
  ⟨r.right,r.left,r.apart.symm,diag_symm r.hit,
    (d.edges _ _ (tri_edges m.shortest.1.1 r.left).1).symm.trans r.hidden,
    r.same.symm,r.second,r.first⟩

theorem forward (m : Completion.scene G s v Y fs)
    (d : layout (cut G v) fs A U) (k : coupled (cut G v) U p q)
    (e : chart (cut G v) Y o p q F H₁) (t : Hinge.pure fs A U) :
    ∃ x y, q x = 1 ∧ q y = 0 ∧ link (cut G v) fs U p x y := by
  obtain ⟨x,y,z,w,r⟩ := Hinge.pure_contact m d k e t
  have i := e.ybit x
  have j := e.ybit y
  have h := r.hit.2
  by_cases v : q x = 1
  · have u : q y = 0 := by omega
    exact ⟨x,y,v,u,one_way m d k t r v u⟩
  have u : q x = 0 := by omega
  have a : q y = 1 := by omega
  exact ⟨y,x,a,u,one_way m d k t (diamond_rev m d r) a u⟩

end Xinghan.Joint.Directed
