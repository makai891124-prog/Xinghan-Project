import FourteenJointSlotsResult

/-! 在同一份真实实现中同时读取三个顶点。三条边共享这三个读数。 -/

namespace Xinghan.Joint.DiamondRead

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

open JointSlots (ac ad frame3)
open Xinghan.Kempe (Two Link paint paint_in paint_out flip swap_proper component_closed)

def pair (p q : V → Bool) (x : V) : Color := (p x,q x)

def pattern (f : V → Color) (x y z : V) :=
  (f x = cC ∧ f y = cA ∧ f z = cD) ∨ (f x = cD ∧ f y = cC ∧ f z = cA)

theorem proper (b : compatible G p q) : Kempe.Proper G.edge (pair p q) := by
  intro x y e t
  rcases b x y e with h|h
  · exact h (congrArg Prod.fst t)
  exact h (congrArg Prod.snd t)

theorem readC (s : sample G l Y Z ρ i₀ p q) (h : cd (grid G l Y Z ρ) N x i₀) :
    pair p q x = cC ∨ pair p q x = cD := by
  have c := FourBeat.supported s x
  change 0 < grid G l Y Z ρ i₀ x (pair p q x) at c
  rcases PulseField.colors (pair p q x) with k|k|k|k
  · rw [k,h.1] at c; omega
  · rw [k,h.2.1] at c; omega
  · exact .inl k
  exact .inr k

theorem readL (s : sample G l Y Z ρ i₀ p q) (h : ac (grid G l Y Z ρ) N y i₀) :
    pair p q y = cA ∨ pair p q y = cC := by
  have c := FourBeat.supported s y
  change 0 < grid G l Y Z ρ i₀ y (pair p q y) at c
  rcases PulseField.colors (pair p q y) with k|k|k|k
  · exact .inl k
  · rw [k,h.2.1] at c; omega
  · exact .inr k
  rw [k,h.2.2.2] at c; omega

theorem readR (s : sample G l Y Z ρ i₀ p q) (h : ad (grid G l Y Z ρ) N z i₀) :
    pair p q z = cA ∨ pair p q z = cD := by
  have c := FourBeat.supported s z
  change 0 < grid G l Y Z ρ i₀ z (pair p q z) at c
  rcases PulseField.colors (pair p q z) with k|k|k|k
  · exact .inl k
  · rw [k,h.2.1] at c; omega
  · rw [k,h.2.2.1] at c; omega
  exact .inr k

theorem together (t : tri G x y z) (s : sample G l Y Z ρ i₀ p q)
    (h : frame3 (grid G l Y Z ρ) N x y z i₀) : pattern (pair p q) x y z := by
  have f := proper s.2.2.1.ok
  have b := f t.1
  have c := f t.2.1
  have d := f t.2.2
  have i := readC s h.top
  have j := readL s h.left
  have k := readR s h.right
  unfold pattern
  grind only

end Xinghan.Joint.DiamondRead
