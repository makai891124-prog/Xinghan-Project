import FourteenDirectedStep

/-! 用有向可达集充当第二个坐标。若它没到另一端，积分给出一条向外的真边。 -/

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

noncomputable def flag (S : V → Prop) (x : V) := if S x then (1:Int) else 0

theorem flag_binary (S : V → Prop) : binary (flag S) := by
  intro x
  unfold flag
  split <;> simp

theorem flag_still (d : layout G fs A U) (p : V → Int) (S : V → Prop)
    (k : ∀ x y, link G fs U p x y → S x → S y)
    (x y : V) (h : G.edge x y) (e : U x y = 0) : flag S x = flag S y := by
  have a := k _ _ ⟨h,.inl e⟩
  have b := k _ _ ⟨G.symm h,.inl ((d.edges _ _ h).symm.trans e)⟩
  unfold flag
  grind only

theorem must_reach (m : Completion.scene G s v Y fs)
    (d : layout (cut G v) fs A U) (t : Hinge.pure fs A U)
    (e : chart (cut G v) Y .t p q F H₁) (b : coupled (cut G v) U p q)
    (S : V → Prop) (k : ∀ x y, link (cut G v) fs U p x y → S x → S y)
    (hot : S (Y .p) ∧ S (Y .q) ∧ S (Y .r)) : S (Y .t) ∨ S (Y .s) := by
  apply Classical.byContradiction
  intro n
  have u : chart (cut G v) Y .t p (flag S) F (fun _ _ => True) :=
    ⟨e.xbit,flag_binary _,e.base,
      by simp [values,next,flag,hot.1,hot.2.1,hot.2.2,
        show ¬ S (Y .t) from fun h => n (.inl h),show ¬ S (Y .s) from fun h => n (.inr h)],
      e.xstep,fun _ _ _ _ => trivial⟩
  obtain ⟨x,y,a,c,r⟩ := forward m d ⟨b.one,flag_still d p S k⟩ u t
  have f := k x y r
  unfold flag at a c
  grind only

theorem isolated (a : Panel G v Y l tones g)
    (bad : ¬DoubleUse G v) (p : V → Int) (y : V) :
    ¬link (cut G v) fs (at_root G v Y g) p (Y .p) y := by
  intro r
  have t : at_root G v Y g (Y .p) y = 2 := by
    simp [at_root,panel,(four_inside a bad).1]
  rcases r.2 with d|d
  · omega
  have := d.1
  omega

end Xinghan.Joint.Directed
