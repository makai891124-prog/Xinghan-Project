import FourteenHalfWindowTriple

/-! 中心处在 AB 层时，邻点的每个分歧至少邻接一个 CD 层的分歧。把十个不等式相加，每个 CD 层至多付两次。 -/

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

noncomputable def frequency (A : Time → V → Color → Int) (N : Int) (y : V) :=
  dial (fun i => mark (splitAt A N i y))

theorem decomposition (a : table G Y N A) (r : alternating A N x) (y : V) :
    frequency A N y = dial (skips A N x y) + dial (other A N x y) := by
  rw [frequency,← NearSplit.plus]
  apply congrArg dial
  funext i
  rcases r i with ⟨h,_⟩|⟨h,_⟩
  · have k : ¬cd A N x i := fun t => NearSplit.separate a ⟨h,t⟩
    simp [skips,other,mark,h,k]
  have k : ¬ab A N x i := fun t => NearSplit.separate a ⟨t,h⟩
  simp [skips,other,mark,h,k]

theorem step (a : table G Y N A) (r : alternating A N x) (g : regular A N y) (i : Time) :
    skips A N x y (i+1) ≤ other A N x y i + other A N x y (i+2) := by
  by_cases k : ab A N x (i+1) ∧ splitAt A N (i+1) y
  · have h₀ := (NearSplit.shift a r i).2.mpr k.1
    have h₂ := (NearSplit.shift a r (i+1)).1.mp k.1
    rw [Ten.two_ticks] at h₂
    have b := next a g i k.2
    unfold skips other mark
    split <;> split <;> split <;> grind only
  have e : skips A N x y (i+1) = 0 := by simp [skips,mark,k]
  rw [e]
  exact Int.add_nonneg (marked _) (marked _)

theorem adjacent (a : table G Y N A) (r : alternating A N x) (g : regular A N y) :
    dial (skips A N x y) ≤ 2 * dial (other A N x y) := by
  have t : dial (fun i => skips A N x y (i+1)) ≤
      dial (fun i => other A N x y i + other A N x y (i+2)) :=
    PhaseMass.mono fun i _ => step a r g i
  rw [dial_one,NearSplit.plus,NearSplit.forward] at t
  omega

theorem large (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (g : regular A N y) (k : dial (hits A N y) ≠ 2) : 5 ≤ frequency A N y := by
  have u := NearSplit.account a r e
  have v := (NearSplit.out a r e).2
  have w := adjacent a r g
  rw [decomposition a r]
  omega

end Xinghan.Joint.HalfWindow
