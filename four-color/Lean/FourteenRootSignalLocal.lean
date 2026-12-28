import FourteenRootSignalCancel

/-! 任意单翻第五位变号的统计量，只由有路接到边界的实现承担。若读数介于正负一之间，每一单位差额都要有真实实现支付。 -/

namespace Xinghan.Joint.RootSignal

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

open RimShell (toggle)
open JointSign (value product)

noncomputable def pinned (G : Graph V) (l : List V) (Y Z : Seat → V)
    (F : (Seat → Bool) → Int) :=
  acc (switchCube l) fun q => mark (rooted G Y q (Z .t)) * row G l Y Z q F

noncomputable def total (G : Graph V) (l : List V) (Y Z : Seat → V) :=
  pinned G l Y Z (fun _ => 1)

theorem localize (n : l.Nodup) (a : fringe G Y Z)
    (h : ∀ ρ, F (toggle ρ .t) = -F ρ) :
    value G l Y Z F = pinned G l Y Z F := by
  unfold value pinned
  rw [exchange]
  apply change
  intro q b
  change row G l Y Z q F = _
  by_cases m : rooted G Y q (Z .t)
  · simp [mark,m]
  rw [cancel n a b m h]
  simp

theorem bound (n : l.Nodup) (a : fringe G Y Z)
    (h : ∀ ρ, F (toggle ρ .t) = -F ρ) (k : ∀ ρ, F ρ ≤ 1) :
    value G l Y Z F ≤ total G l Y Z := by
  rw [localize n a h]
  refine PhaseMass.mono fun q _ => ?_
  apply Int.mul_le_mul_of_nonneg_left _ (marked _)
  exact PhaseMass.mono fun p _ => Int.mul_le_mul_of_nonneg_left (k _) (marked _)

theorem bounds (n : l.Nodup) (a : fringe G Y Z)
    (h : ∀ ρ, F (toggle ρ .t) = -F ρ) (k : ∀ ρ, -1 ≤ F ρ ∧ F ρ ≤ 1) :
    -total G l Y Z ≤ value G l Y Z F ∧ value G l Y Z F ≤ total G l Y Z := by
  refine ⟨?_,bound n a h fun ρ => (k ρ).2⟩
  have t := bound (F := fun ρ => -F ρ) n a (by intro ρ; rw [h]) (by
    intro ρ
    have u := (k ρ).1
    omega)
  rw [JointSign.minus] at t
  omega

end Xinghan.Joint.RootSignal
