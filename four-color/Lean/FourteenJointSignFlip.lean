import FourteenJointSignGroup

/-! 整体反向后取负的任意整数观测，其真实实现总和为零。用一个相位位定向，再保留任意相对位数据，两个方向的行数精确相等。 -/

namespace Xinghan.Joint.JointSign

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

theorem inverse (ρ : Seat → Bool) : opposite (opposite ρ) = ρ := by
  funext i
  simp [opposite]

theorem reflect (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (F : (Seat → Bool) → Int) :
    value (cut G v) l Y Z (fun ρ => F (opposite ρ)) = value (cut G v) l Y Z F := by
  rw [expand,expand,← IndependentFields.reindex no_repeat inverse (fun _ _ => member _)
    (fun ρ => F ρ * mass (cut G v) l Y Z ρ)]
  exact change fun ρ _ => congrArg (fun m => F (opposite ρ) * m) (PhaseMass.equal n w d a ρ)

theorem minus (G : Graph V) (l : List V) (Y Z : Seat → V) (F : (Seat → Bool) → Int) :
    value G l Y Z (fun ρ => -F ρ) = -value G l Y Z F := by
  rw [expand,expand,← Int.neg_one_mul,← factor]
  exact change fun _ _ => by simp [Int.neg_mul]

theorem vanishes (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (h : ∀ ρ, F (opposite ρ) = -F ρ) :
    value (cut G v) l Y Z F = 0 := by
  have e := reflect n w d a F
  simp only [h] at e
  rw [minus] at e
  omega

theorem fair (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (h : ∀ ρ, P₄ (opposite ρ) ↔ P₄ ρ) (i : Seat) :
    value (cut G v) l Y Z (fun ρ => mark (P₄ ρ ∧ ρ i = true)) =
    value (cut G v) l Y Z (fun ρ => mark (P₄ ρ ∧ ρ i = false)) := by
  rw [← reflect n w d a (fun ρ => mark (P₄ ρ ∧ ρ i = true))]
  simp only [h]
  simp [opposite]

def relative (i : Seat) (ρ : Seat → Bool) (j : Seat) := ρ j ^^ ρ i

theorem independent (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (i : Seat) (P : (Seat → Bool) → Prop) :
    value (cut G v) l Y Z (fun ρ => mark (P (relative i ρ) ∧ ρ i = true)) =
    value (cut G v) l Y Z (fun ρ => mark (P (relative i ρ) ∧ ρ i = false)) := by
  refine fair (P₄ := fun ρ => P (relative i ρ)) n w d a ?_ i
  intro ρ
  have f : relative i (opposite ρ) = relative i ρ := by
    funext j
    simp [relative,opposite]
  rw [f]

end Xinghan.Joint.JointSign
