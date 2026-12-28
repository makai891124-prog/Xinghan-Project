import FourteenDiamondReadLock

/-! 三角面两种读数都实际出现。取对边另一侧的第三点，其余地只剩 B 或跟随中心。 -/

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

theorem both (n : 0 < N) (h : frame3 (grid G l Y Z ρ) N x y z i₀) :
    (∃ p q, sample G l Y Z ρ i₀ p q ∧ pair p q x = cC) ∧
    (∃ r t, sample G l Y Z ρ i₀ r t ∧ pair r t x = cD) := by
  have k := h.top
  unfold cd at k
  have a : 0 < grid G l Y Z ρ i₀ x cC := by omega
  have b : 0 < grid G l Y Z ρ i₀ x cD := by omega
  obtain ⟨p,j,q,m,c,u⟩ := (InsideSplit.seen _ _ _ _ _ _ _ _).mp a
  obtain ⟨r,d,t,f,g,v⟩ := (InsideSplit.seen _ _ _ _ _ _ _ _).mp b
  exact ⟨⟨p,q,⟨j,m,c⟩,u⟩,⟨r,t,⟨d,f,g⟩,v⟩⟩

theorem separated (e : tri G x y z) (n : 0 < N)
    (h : frame3 (grid G l Y Z ρ) N x y z i₀) :
    ∃ p q r t, sample G l Y Z ρ i₀ p q ∧ sample G l Y Z ρ i₀ r t ∧
      ¬joined G l Y Z ρ i₀ p q r t := by
  obtain ⟨⟨p,q,b,u⟩,⟨r,t,c,v⟩⟩ := both n h
  exact ⟨p,q,r,t,b,c,fun z => bounds.2.2 (u.symm.trans ((locked e h z).1.trans v))⟩

theorem other_side (e : tri G x y z) (u : G.edge w y) (v : G.edge w z)
    (h : frame3 (grid G l Y Z ρ) N x y z i₀) (b : sample G l Y Z ρ i₀ p q) :
    pair p q w = cB ∨ pair p q w = pair p q x := by
  have j := proper b.2.2.1.ok u
  have k := proper b.2.2.1.ok v
  have a := PulseField.colors (pair p q w)
  have m := together e b h
  unfold pattern at m
  grind only

theorem fixed (e : tri G x y z) (u : G.edge w y) (v : G.edge w z) (n : 0 < N)
    (h : frame3 (grid G l Y Z ρ) N x y z i₀)
    (a : ∀ p q, sample G l Y Z ρ i₀ p q → pair p q w = α) : α = cB := by
  obtain ⟨⟨p,q,b,m⟩,⟨r,t,c,k⟩⟩ := both n h
  have j := other_side e u v h b
  have d := other_side e u v h c
  have l := a _ _ b
  have f := a _ _ c
  have z := bounds.2.2
  grind only

end Xinghan.Joint.DiamondRead
