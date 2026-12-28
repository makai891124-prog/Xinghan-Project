import FourteenRootAxisOuter

/-! 同号面还原为四色互异的两张相邻三角面。公共边在原图上保持第一位。 -/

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

theorem flip_label (n : roots G v Y g x) (k : roots G v Y g y) :
    at_root G v Y g x y = (1 - direction (g x) (g y)) % 3 := by
  simp [at_root,panel,n,k,observed]

theorem first_bit (n : roots G v Y g x) (k : roots G v Y g y)
    (e : at_root G v Y g x y = 1) : (g x).1 = (g y).1 := by
  rw [flip_label n k] at e
  unfold direction at e
  split at e
  · assumption
  split at e <;> omega

theorem different (m : Completion.scene G s v Y fs)
    (d : layout (cut G v) fs (only (roots G v Y g)) (at_root G v Y g))
    (r : diamond fs (at_root G v Y g) p q x y z w)
    (a : only (roots G v Y g) x y z) (b : only (roots G v Y g) y x w) : g z ≠ g w := by
  intro k
  let U := at_root G v Y g
  have u : U y z = U y w := by
    unfold U
    rw [flip_label a.2.1 a.2.2,flip_label b.1 b.2.2,k]
  have j := restore_piece m d
  have h : Axis.read U y z x = Axis.read U y x w :=
    (j.agree _ _ _ r.left).symm.trans r.same
  have l : signed (Axis.read U y z x) := j.on_set _ _ _ (rotate r.left)
    ((d.set _ _ _ r.left).mp a)
  unfold signed Axis.read mid turn at *
  rw [u] at h l
  omega

theorem root_diamond (m : Completion.scene G s v Y fs)
    (a : Panel G v Y l tones g) (bad : ¬DoubleUse G v) :
    ∃ x y z w, CyclicFace fs x y z ∧ CyclicFace fs y x w ∧
      roots G v Y g x ∧ roots G v Y g y ∧ roots G v Y g z ∧ roots G v Y g w ∧
      (g x).1 = (g y).1 ∧ Kempe.Distinct g x y z w ∧
      junction (cut G v) Y fs (at_root G v Y g) .t x y ∧ ¬Core.outer Y x y := by
  obtain ⟨d,n,u,τ,h,t⟩ := root_data m a bad
  obtain ⟨p,q,x,y,z,w,k,j,r⟩ := Hinge.strong m bad h t d n u
  have b := u _ _ _ k.left k.hidden
  obtain ⟨e,f,i⟩ := tri_edges m.shortest.1.1 k.left
  obtain ⟨_,s,l⟩ := tri_edges m.shortest.1.1 k.right
  have c := u _ _ _ k.right ((d.edges _ _ e).symm.trans k.hidden)
  have v₀ := a.proper
  exact ⟨x,y,z,w,k.left,k.right,b.1,b.2.1,b.2.2,c.2.2,first_bit b.1 b.2.1 k.hidden,
    ⟨v₀ _ _ e,(v₀ _ _ i).symm,v₀ _ _ s,v₀ _ _ f,(v₀ _ _ l).symm,
      different m d k b c⟩,j,r⟩

end Xinghan.Joint.RootAxis
