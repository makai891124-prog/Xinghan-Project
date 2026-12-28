import FourteenRootAxisRoots

/-! 选区外面保留已知着色。两张方向表在外圈的读数都能从五个位置直接确定。 -/

namespace Xinghan.Joint.RootAxis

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

theorem root_outer (p : Panel G v Y l tones g) (bad : ¬DoubleUse G v) :
    normalized Y (panel (observed g) (roots G v Y g)) .t ∧
    values (Axis.outer Y (other (observed g) (roots G v Y g))) .p 1 2 2 2 0 := by
  obtain ⟨a,b,c,d,e⟩ := rim_colors p
  obtain ⟨u,r,t,k,h⟩ := four_inside p bad
  simp only [normalized,values,Axis.outer,next,panel,other,observed,a,b,c,d,e,u,r,t,k,h,
    false_and,and_false,and_self,↓reduceIte]
  exact ⟨⟨trivial,trivial,rfl,rfl,rfl⟩,⟨rfl,trivial,trivial,trivial,rfl⟩⟩

theorem outside_seen (m : Completion.scene G s v Y fs) (u : layout (cut G v) fs A U)
    (q : values (Axis.outer Y U) .p 1 2 2 2 0) : seen Y fs (Axis.read U) := by
  obtain ⟨a,b,_⟩ := q
  refine ⟨next .p,?_⟩
  rw [boundary_step m u.edges (read_spec U fs),a,b]
  omega

noncomputable def at_root (G : Graph V) (v : V) (Y : Seat → V) (g : V → Color) :=
  panel (observed g) (roots G v Y g)

theorem root_data (m : Completion.scene G s v Y fs)
    (p : Panel G v Y l tones g) (bad : ¬DoubleUse G v) :
    layout (cut G v) fs (only (roots G v Y g)) (at_root G v Y g) ∧
    normalized Y (at_root G v Y g) .t ∧ Hinge.pure fs (only (roots G v Y g)) (at_root G v Y g) ∧
    ∃ τ, piece Y fs (rest (only (roots G v Y g))) τ ∧ seen Y fs τ := by
  obtain ⟨a,b,c⟩ := selection m p.proper (root_stable p)
  obtain ⟨i,j⟩ := root_outer p bad
  exact ⟨a,i,c,_,restore_piece m b,outside_seen m b j⟩

end Xinghan.Joint.RootAxis
