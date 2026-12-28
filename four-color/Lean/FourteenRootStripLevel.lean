import FourteenRootAxisResult

/-! 同一双色分量内的边取方向二，所以沿两根分别保持各自的阶跃值。 -/

namespace Xinghan.Joint.RootStrip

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

open Xinghan.Joint.Area
variable {H₁ : V → V → Prop}

def bridge (G : Graph V) (v : V) (Y : Seat → V) (g : V → Color) (x y : V) :=
  (ac G v Y g x ∧ bd G v Y g y) ∨ (bd G v Y g x ∧ ac G v Y g y)

theorem axis_two {a b : Color} (e : direction a b = 2) (h : Proper G.edge g)
    (u : G.edge x y) (s : g x = a ∨ g x = b) (t : g y = a ∨ g y = b) :
    observed g x y = 2 := by
  have d := h _ _ u
  unfold observed
  have k := dir_symm b a
  grind only

theorem walk_const {a b : Color} (e : direction a b = 2) (h : Proper (cut G v).edge g)
    (c : coupled (cut G v) (at_root G v Y g) p q)
    (r : Link (cut G v).edge g a b x y) : p x = p y := by
  induction r with
  | start => rfl
  | @step i j l t u ih =>
    have f : (cut G v).edge i j := t.elim id (fun n => (cut G v).symm n)
    have k := axis_two e h f l.ends u
    apply ih.trans
    apply c.one _ _ f
    unfold at_root panel
    rw [k]
    split <;> rfl

theorem levels (a : Panel G v Y l tones g) (c : coupled (cut G v) (at_root G v Y g) p q)
    (t : chart (cut G v) Y .t p q F H₁) :
    (∀ x, ac G v Y g x → p x = 1) ∧ (∀ x, bd G v Y g x → p x = 0) := by
  obtain ⟨_,_,i,j,_⟩ := t.base
  constructor
  · exact fun _ r => (walk_const (a := tones .A) (b := tones .C) rfl a.proper c r).symm.trans j
  exact fun _ r => (walk_const (a := tones .B) (b := tones .D) rfl a.proper c r).symm.trans i

end Xinghan.Joint.RootStrip
