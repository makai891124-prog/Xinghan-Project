import FourteenRimShellPins

/-! 同时确定五个真实第三点的邻接表，排除点的重合。即使同一边有多个共同邻点也可任取。 -/

namespace Xinghan.Joint.RimShell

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

open Relative (one)
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
variable {Z U : Seat → V} {ρ τ : Seat → Bool} {i₁ i₂ : Seat}

open RimPhase (state fringe phase roll tick track rooted)
open IndependentFields (shift translate member)
open SignedSum (acc mark)
variable {k₀ : Nat} {P : V → Prop} {X : Type}

open PhaseSteps (opposite feasible)
open Xinghan.Fixed (switchCube cube_nodup)
open AgreeSwitch (flipAt)
variable {P₃ : List X} {F' H' : X → Int}

open SignedSum (change marked nn factor exchange)
open PhaseMass (mass)
variable {F : (Seat → Bool) → Int} {P₄ : (Seat → Bool) → Prop} {is : List Seat}


open PhaseSteps (code wheel onward reverse five_roll five_tick)
variable {I : Type} {i₃ : Seat} {τ' : Seat → Bool}

theorem all (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (i : Seat) : exactAt (cut G v) Y Z i := by
  have w₁ := wheel w
  have w₂ := wheel w₁
  have w₃ := wheel w₂
  have a₁ := RimPhase.fringe_roll a
  have a₂ := RimPhase.fringe_roll a₁
  have a₃ := RimPhase.fringe_roll a₂
  have h₁ := onward w d a h
  have h₂ := onward w₁ d a₁ h₁
  have h₃ := onward w₂ d a₂ h₂
  have h₄ := onward w₃ d a₃ h₃
  cases i with
  | s => exact tight w d a h
  | p => exact back (tight w₁ d a₁ h₁)
  | r => exact back (back (tight w₂ d a₂ h₂))
  | t => exact back (back (back (tight w₃ d a₃ h₃)))
  | q => exact back (back (back (back (tight (wheel w₃) d (RimPhase.fringe_roll a₃) h₄))))

theorem ports (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (i j : Seat) :
    (cut G v).edge (Z i) (Y j) ↔ (j = i ∨ j = next i) := by
  refine ⟨all w d a h i j,?_⟩
  rintro (rfl|rfl)
  · exact (a _).2.2
  exact (cut G v).symm (a _).2.1

theorem distinct (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) : Function.Injective Z := by
  intro i j e
  have k := all w d a h i j (by rw [e]; exact (a _).2.2)
  have f := all w d a h j i (by rw [← e]; exact (a _).2.2)
  rcases k with k|k
  · exact k.symm
  rcases f with f|f
  · exact f
  rw [k] at f
  cases i <;> contradiction

end Xinghan.Joint.RimShell
