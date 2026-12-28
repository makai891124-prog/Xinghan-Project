import FourteenHingeSign

/-! 若交会边两侧都不是空面，两项各为单位，严格负和使两面同号。 -/

namespace Xinghan.Joint.Hinge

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
open Xinghan.Joint.Area

def pure (fs : List (Face V)) (A : V → V → V → Prop) (U : V → V → Int) :=
  ∀ x y z, CyclicFace fs x y z → U x y = 1 → A x y z

structure diamond (fs : List (Face V)) (U : V → V → Int) (p q : V → Int)
    (x y z w : V) : Prop where
  left : CyclicFace fs x y z
  right : CyclicFace fs y x w
  apart : z ≠ w
  hit : diagonal p q x y
  hidden : U x y = 1
  same : Axis.read U x y z = Axis.read U y x w
  first : twice p q x y z = -1
  second : twice p q y x w = -1

theorem paired_contact (m : Completion.scene G s v Y fs)
    (h : layout (cut G v) fs A U) (k : coupled (cut G v) U p q)
    (e : chart (cut G v) Y o p q F H₁)
    (l : CyclicFace fs x y z) (r : CyclicFace fs y x w)
    (n : z ≠ w) (d : diagonal p q x y) (a : A x y z) (b : A y x w)
    (t : twice p q x y z + twice p q y x w < 0) : diamond fs U p q x y z w := by
  have u := shade h k (tri_edges m.shortest.1.1 l).1 d
  have v := shade h k (tri_edges m.shortest.1.1 r).1 (diag_symm d)
  have c := area_sign m h k l a u
  have f := area_sign m h k r b v
  have rev : (p x - p y)*(q x - q y) = (p y - p x)*(q y - q x) := by grind only
  rw [rev] at f
  have i := (restore_piece m h).on_set _ _ _ l a
  have j := (restore_piece m h).on_set _ _ _ r b
  refine ⟨l,r,n,d,u,?_,?_,?_⟩
  all_goals
    rcases unit_steps e.xbit e.ybit d with s|s <;> rw [s] at c f <;>
      unfold signed at i j <;> omega

theorem pure_contact (m : Completion.scene G s v Y fs)
    (h : layout (cut G v) fs A U) (k : coupled (cut G v) U p q)
    (e : chart (cut G v) Y o p q F H₁) (t : pure fs A U) :
    ∃ x y z w, diamond fs U p q x y z w := by
  obtain ⟨x,y,z,w,l,r,n,d,s⟩ := pair_witness m e
  have u := shade h k (tri_edges m.shortest.1.1 l).1 d
  have v := shade h k (tri_edges m.shortest.1.1 r).1 (diag_symm d)
  exact ⟨x,y,z,w,paired_contact m h k e l r n d (t _ _ _ l u) (t _ _ _ r v) s⟩

end Xinghan.Joint.Hinge
