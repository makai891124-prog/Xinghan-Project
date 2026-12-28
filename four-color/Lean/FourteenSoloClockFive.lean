import FourteenSoloClockCover

/-! 将十处的下界和上界一起用。最小覆盖取等后，每一处的相邻两项都只能恰为一。 -/

namespace Xinghan.Joint.SoloClock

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

theorem twice (F : Time → Int) : dial (fun i => F i + F (i+1)) = dial F + dial F := by
  have h := PulseMass.plus (List.finRange 10) F (fun i => F (i+1))
  exact h.symm.trans (congrArg (fun t => dial F + t) (dial_one F))

theorem trice (F : Time → Int) :
    dial (fun i => F i + F (i+1) + F (i+1+1)) = dial F + dial F + dial F := by
  have k := dial_one (fun i => F (i+1))
  have e : dial (fun i => F (i+1+1)) = dial F := k.trans (dial_one F)
  have a : dial (fun i => F i + F (i+1) + F (i+1+1)) =
      dial (fun i => F i + F (i+1)) + dial (fun i => F (i+1+1)) :=
    (PulseMass.plus _ _ _).symm
  rw [a,twice,e]

theorem exact (F : Time → Int) (o : dial F % 2 = 1)
    (m : ∀ i, 1 ≤ F i + F (i+1)) (g : ∀ i, F i + F (i+1) + F (i+1+1) ≤ 2) :
    dial F = 5 ∧ ∀ i, F i + F (i+1) = 1 := by
  have low : dial (fun _ => 1) ≤ dial (fun i => F i + F (i+1)) :=
    PhaseMass.mono (fun i _ => m i)
  have high : dial (fun i => F i + F (i+1) + F (i+1+1)) ≤ dial (fun _ => 2) :=
    PhaseMass.mono (fun i _ => g i)
  rw [twice,show dial (fun _ => 1) = 10 from rfl] at low
  rw [trice,show dial (fun _ => 2) = 20 from rfl] at high
  have k : dial F = 5 := by omega
  let H := fun i => F i + F (i+1) - 1
  have t : dial H + dial (fun _ => 1) = dial (fun i => F i + F (i+1)) := by
    have l := PulseMass.plus (List.finRange 10) H (fun _ => 1)
    simpa only [H,Int.sub_add_cancel,acc,dial] using l
  rw [twice,k,show dial (fun _ => 1) = 10 from rfl] at t
  refine ⟨k,fun i => ?_⟩
  have y : ∀ j ∈ List.finRange 10, 0 ≤ H j := fun j _ => Int.sub_nonneg_of_le (m j)
  have f : ¬0 < H i := fun e => by
    have a : 0 < dial H := (SignedSum.positive y).mpr ⟨i,List.mem_finRange i,e⟩
    omega
  unfold H at f
  have h := m i
  omega

end Xinghan.Joint.SoloClock
