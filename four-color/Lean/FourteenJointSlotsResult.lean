import FourteenJointSlotsPins

/-! 把三个时刻的全部颜色计数确定下来。 -/

namespace Xinghan.Joint.JointSlots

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

open NearSplit (regular skips hits other)
open TenSlices (grid)

open HalfWindow (half hole frequency)

open TightSlots (tightAt)
open PulseField (turnSum)
open Area (add_faces)

open FanWinding (core hit across piece)
variable {L : V → Time}

open SharedTruth (sample)
open TenSlices (frame signs)
open IndependentFields (member)
variable {α β γ δ : Color} {f₀ f₁ f₂ : V → Color}

def ac (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :=
  2 * A i x cA = N ∧ A i x cB = 0 ∧ 2 * A i x cC = N ∧ A i x cD = 0

def ad (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :=
  2 * A i x cA = N ∧ A i x cB = 0 ∧ A i x cC = 0 ∧ 2 * A i x cD = N

theorem center (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (g : regular A N y) : ab A N y i₀ := by
  have b := HalfWindow.startB a r h g
  have t := a_half a r h g (HalfWindow.split a b)
  have d := a.sum i₀ y
  have e := a.nn i₀ y cC
  have f := a.nn i₀ y cD
  unfold half at b t
  unfold ab
  omega

theorem after (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (g : regular A N y) : ac A N y (i₀+1) := by
  have b : half A N y (i₀+1) cC := by
    unfold half
    rw [← a.second]
    exact HalfWindow.startB a r h g
  have t := a_half a r h g (HalfWindow.split a b)
  have d := a.sum (i₀+1) y
  have e := a.nn (i₀+1) y cB
  have f := a.nn (i₀+1) y cD
  unfold half at b t
  unfold ac
  omega

theorem before (a : table G Y N A) (r : alternating A N x) (h : hole A N x y (i₀+1))
    (g : regular A N y) : ad A N y i₀ := by
  have b : half A N y i₀ cD := by
    unfold half
    rw [a.start]
    exact HalfWindow.startB a r h g
  have t := a_half a r h g (HalfWindow.split a b)
  have d := a.sum i₀ y
  have e := a.nn i₀ y cB
  have f := a.nn i₀ y cC
  unfold half at b t
  unfold ad
  omega

structure frame3 (A : Time → V → Color → Int) (N : Int) (x y z : V) (i : Time) : Prop where
  top : cd A N x i
  left : ac A N y i
  right : ad A N z i

theorem times (a : table G Y N A) (r : alternating A N x) (h : hole A N x y i₀)
    (k : hole A N x z (i₀+2)) (b : regular A N y) (c : regular A N z) :
    frame3 A N x y z (i₀+1) := by
  rw [← Ten.two_ticks] at k
  exact ⟨(NearSplit.shift a r _).1.mp (((h _).mpr rfl).1),after a r h b,before a r k c⟩

end Xinghan.Joint.JointSlots
