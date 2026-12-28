import FourteenFourBeatResult

/-! 固定单点交替的中心，邻点的严格 D 多数只能落在中心为 AB 的五层，且一次同时覆盖相隔两层的两个 AB 位置。 -/

namespace Xinghan.Joint.NearSplit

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

def regular (A : Time → V → Color → Int) (N : Int) (x : V) := ∀ i, ¬forked A N i x

theorem separate (a : table G Y N A) : ¬(ab A N x i₀ ∧ cd A N x i₀) := by
  rintro ⟨h,k⟩
  have t := a.pos
  have b := h.2.1
  rw [k.2.1] at b
  omega

theorem shift (a : table G Y N A) (r : alternating A N x) (i : Time) :
    (ab A N x i ↔ cd A N x (i+1)) ∧
    (cd A N x i ↔ ab A N x (i+1)) := by
  rcases r i with ⟨h,k⟩|⟨h,k⟩
  · exact ⟨iff_of_true h k,iff_of_false (fun g => separate a ⟨h,g⟩)
      (fun g => separate a ⟨g,k⟩)⟩
  exact ⟨iff_of_false (fun g => separate a ⟨g,h⟩)
    (fun g => separate a ⟨k,g⟩),iff_of_true h k⟩

theorem again (a : table G Y N A) (r : alternating A N x) (i : Time) :
    ab A N x i ↔ ab A N x (i+2) := by
  rw [← Ten.two_ticks]
  exact (shift a r i).1.trans (shift a r (i+1)).2

theorem starts (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (h : heavy A N y i₀) : ab A N x i₀ := by
  rcases r i₀ with ⟨g,_⟩|⟨g,_⟩
  · exact g
  have u := a.separate i₀ x y e cD
  have f := g.2.2.2
  unfold heavy at h
  omega

end Xinghan.Joint.NearSplit
