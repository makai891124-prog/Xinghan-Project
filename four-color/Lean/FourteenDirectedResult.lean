import FourteenDirectedCut

/-! 在原顶点间从第二席走到第四席。只用保留的跨根边，遇到方向一必须按同号面规定的方向走。 -/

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

theorem walk (m : Completion.scene G s v Y fs) (a : Panel G v Y l tones g)
    (bad : ¬DoubleUse G v) (e : chart (cut G v) Y .t p q F H₁)
    (b : coupled (cut G v) (at_root G v Y g) p q) :
    path (link (cut G v) fs (at_root G v Y g) p) (Y .q) (Y .s) := by
  obtain ⟨d,n,u,_⟩ := root_data m a bad
  let R := link (cut G v) fs (at_root G v Y g) p
  let S (x : V) := x = Y .p ∨ path R (Y .q) x
  have k (x y : V) (t : R x y) (h : S x) : S y := by
    rcases h with rfl|h
    · exact False.elim (isolated a bad p _ t)
    exact .inr (.step h t)
  have z : R (Y .q) (Y .r) := ⟨a.wheel.edge .q,.inl n.2.2.1⟩
  have r : R (Y .t) (Y .s) := by
    have h := a.wheel.edge .s
    exact ⟨(cut G v).symm h,.inl ((d.edges _ _ h).symm.trans n.2.2.2.2)⟩
  have t := must_reach m d u e b S k ⟨.inl rfl,.inr .start,.inr (.step .start z)⟩
  have f : S (Y .s) := t.elim (k _ _ r) id
  exact f.resolve_left (fun h => by cases rim_inj m.wheel h)

theorem locked_path (m : Completion.scene G s v Y fs) (a : Panel G v Y l tones g)
    (bad : ¬DoubleUse G v) :
    ∃ p, (∀ x, ac G v Y g x → p x = 1) ∧ (∀ x, bd G v Y g x → p x = 0) ∧
      path (link (cut G v) fs (at_root G v Y g) p) (Y .q) (Y .s) := by
  obtain ⟨p,q,e,t⟩ := two_cuts m a bad
  obtain ⟨h,k⟩ := levels a t e
  exact ⟨p,h,k,walk m a bad e t⟩

theorem within (a : Panel G v Y l tones g)
    (r : link (cut G v) fs (at_root G v Y g) p x y) : bridge G v Y g x y := by
  apply crossing a r.1
  rcases r.2 with h|h
  · omega
  have := h.1
  omega

end Xinghan.Joint.Directed
