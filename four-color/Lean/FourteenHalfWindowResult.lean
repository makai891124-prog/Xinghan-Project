import FourteenHalfWindowTripleOnly

/-! 邻点无三色分歧时，无严格多数的层数恰为三或至少五。数量为三恰好对应两次严格 D 多数。 -/

namespace Xinghan.Joint.HalfWindow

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

theorem moveOne (i j : Time) : i+1 = j+1 ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have k := congrArg Fin.val h
    simp only [Fin.val_add] at k
    omega
  exact fun h => congrArg (fun t => t+1) h

theorem far (i : Time) : i ≠ i+1+1 := by
  intro h
  rw [Ten.two_ticks] at h
  have f := congrArg Fin.val h
  rw [Fin.val_add] at f
  change i.val = (i.val+2)%10 at f
  omega

theorem three (a : table G Y N A) (r : alternating A N x)
    (h : hole A N x y i₀) (g : regular A N y) : frequency A N y = 3 := by
  obtain ⟨i,rfl⟩ := SoloClock.prev i₀
  change Ten.mass (fun t => splitAt A N t y) (fun _ => 1) = 3
  exact Ten.mass_three _ (EqualEvents.diff i) (far i) (EqualEvents.diff (i+1))
    (fun t => (event a r h g t).trans (or_congr (moveOne _ _) Iff.rfl))

theorem gap (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (g : regular A N y) : frequency A N y = 3 ∨ 5 ≤ frequency A N y := by
  by_cases t : dial (hits A N y) = 2
  · obtain ⟨i,h⟩ := hole_of_two a r e t
    exact .inl (three a r h g)
  exact .inr (large a r e g t)

theorem tight (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (g : regular A N y) : frequency A N y = 3 ↔ dial (hits A N y) = 2 := by
  constructor
  · intro h
    exact Classical.byContradiction fun k => by have z := large a r e g k; omega
  intro h
  obtain ⟨i,k⟩ := hole_of_two a r e h
  exact three a r k g

end Xinghan.Joint.HalfWindow
