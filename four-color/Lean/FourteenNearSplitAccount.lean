import FourteenNearSplitLocal

/-! 十层按同一个原顶点相加。中心的五个 AB 层中，邻点严格 D 多数的数目乘二，再加未覆盖层数，恰等于五。 -/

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

theorem plus (F P : Time → Int) :
    dial (fun i => F i + P i) = dial F + dial P := (PulseMass.plus _ _ _).symm

theorem forward (F : Time → Int) : dial (fun i => F (i+2)) = dial F := by
  simp only [← Ten.two_ticks]
  exact (dial_one (fun i => F (i+1))).trans (dial_one F)

theorem five (a : table G Y N A) (r : alternating A N x) :
    dial (fun i => mark (ab A N x i)) = 5 := by
  have g (i) : mark (ab A N x i) + mark (ab A N x (i+1)) = 1 := by
    rw [← (shift a r i).2]
    rcases r i with ⟨b,_⟩|⟨b,_⟩
    · have h : ¬cd A N x i := fun k => separate a ⟨b,k⟩
      simp [mark,b,h]
    have h : ¬ab A N x i := fun k => separate a ⟨k,b⟩
    simp [mark,b,h]
  have k := SoloClock.twice (fun i => mark (ab A N x i))
  simp only [g] at k
  rw [show dial (fun _ => 1) = 10 from rfl] at k
  omega

theorem account (a : table G Y N A) (r : alternating A N x) (e : G.edge x y) :
    dial (skips A N x y) + 2 * dial (hits A N y) = 5 := by
  have k := congrArg dial (funext (localCount a r e))
  rw [plus,plus,forward,forward,forward (fun i => mark (ab A N x i)),five a r] at k
  omega

theorem out (a : table G Y N A) (r : alternating A N x) (e : G.edge x y) :
    1 ≤ dial (skips A N x y) ∧ dial (hits A N y) ≤ 2 := by
  have b := account a r e
  have u : 0 ≤ dial (skips A N x y) := SignedSum.nn fun _ _ => marked _
  omega

theorem miss (a : table G Y N A) (r : alternating A N x) (e : G.edge x y) :
    ∃ i, ab A N x i ∧ splitAt A N i y := by
  have u : 0 < acc (List.finRange 10) (skips A N x y) := (out a r e).1
  obtain ⟨i,_,k⟩ := (SignedSum.positive (fun _ _ => marked _)).mp u
  exact ⟨i,(SignedSum.yes _).mp k⟩

end Xinghan.Joint.NearSplit
