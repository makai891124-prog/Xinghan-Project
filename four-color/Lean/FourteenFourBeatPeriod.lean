import FourteenFourBeatPoint

/-! 颜色轮转不是附加时间假设。在交替点上，它对每一条与这些联合组相容的真实轨道都成立。 -/

namespace Xinghan.Joint.FourBeat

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

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

open EqualEvents (Event spot tie link clash carry changeBit forked)
variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

variable {K : (V → Bool) → (V → Bool) → Prop} {η : Seat → Bool}

open SharedTruth (date happens sample spread Chain nextDay)
variable {T : Chain V} {n₀ m₀ : Nat}

open TimeTrace (lag)
variable {s₁ : List (Edge (Event V))} {α : Int}

open EventBudget (flux crossing stays)
variable {i₄ : Time}

open Xinghan.Ten (dial dial_one)
open PulseLoop (windingCycle)

open SoloClock (ab cd alternating)

def nextColor (c : Color) := (c.2,!c.1)

theorem rotate (a : alternating (grid G l Y Z ρ) N x) (k : spread G l Y Z ρ T) (n : Nat) :
    read T x (n+1) = nextColor (read T x n) :=
  Prod.ext (congrFun (k.same n) x) (half a k n)

theorem twice (a : alternating (grid G l Y Z ρ) N x) (k : spread G l Y Z ρ T) (n : Nat) :
    read T x (n+2) = (! (T n).1 x,! (T n).2 x) := by
  rw [show n+2 = n+1+1 from rfl,rotate a k,rotate a k]
  rfl

theorem period (a : alternating (grid G l Y Z ρ) N x) (k : spread G l Y Z ρ T) (n : Nat) :
    read T x (n+4) = read T x n ∧ read T x (n+1) ≠ read T x n ∧
      read T x (n+2) ≠ read T x n ∧ read T x (n+3) ≠ read T x n := by
  have h (c : Color) :
      nextColor (nextColor (nextColor (nextColor c))) = c ∧ nextColor c ≠ c ∧
      nextColor (nextColor c) ≠ c ∧ nextColor (nextColor (nextColor c)) ≠ c := by
    rcases c with ⟨p,q⟩
    cases p <;> cases q <;> decide
  change read T x (n+1+1+1+1) = _ ∧ read T x (n+1) ≠ _ ∧
    read T x (n+1+1) ≠ _ ∧ read T x (n+1+1+1) ≠ _
  simp only [rotate a k]
  exact h _

theorem ten (a : alternating (grid G l Y Z ρ) N x) (k : spread G l Y Z ρ T) (n : Nat) :
    read T x (n+10) = (! (T n).1 x,! (T n).2 x) := by
  rw [show n+10 = n+2+4+4 from rfl,(period a k _).1,(period a k _).1,twice a k]

end Xinghan.Joint.FourBeat
