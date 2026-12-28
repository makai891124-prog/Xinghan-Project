import FourteenRimPhaseControl

/-! 以开头那一对报告为任意起点，连续五步后五个物理第三点同时翻位。五步只复原起读位置，不能复原这份五位记录。 -/

namespace Xinghan.Joint.PhaseSteps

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

def feasible (G : Graph V) (Y Z : Seat → V) (ρ : Seat → Bool) :=
  ∃ p q, state G Y p q ∧ phase Z p q = ρ

def opposite (ρ : Seat → Bool) (i : Seat) := !(ρ i)

theorem wheel (w : Wheel G v Y) : Wheel G v (roll Y) := w.view .r

theorem five_roll (Z : Seat → V) :
    roll (roll (roll (roll (roll Z)))) = Z := by
  funext i
  cases i <;> rfl

theorem five_tick (ρ : Seat → Bool) :
    tick (tick (tick (tick (tick ρ)))) = opposite ρ := by
  funext i
  cases i <;> simp [tick,atSeat,next,opposite]

theorem onward (w : Wheel G v Y) (d : ¬ DoubleUse G v)
    (a : fringe (cut G v) Y Z) (h : feasible (cut G v) Y Z ρ) :
    feasible (cut G v) (roll Y) (roll Z) (tick ρ) := by
  obtain ⟨p,q,b,rfl⟩ := h
  obtain ⟨r,i,u⟩ := RimPhase.actual w d b a
  exact ⟨q,r,i,u⟩

theorem reverse (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (h : feasible (cut G v) Y Z ρ) :
    feasible (cut G v) Y Z (opposite ρ) := by
  have h₁ := onward w d a h
  have w₁ := wheel w
  have a₁ := RimPhase.fringe_roll a
  have h₂ := onward w₁ d a₁ h₁
  have w₂ := wheel w₁
  have a₂ := RimPhase.fringe_roll a₁
  have h₃ := onward w₂ d a₂ h₂
  have w₃ := wheel w₂
  have a₃ := RimPhase.fringe_roll a₂
  have h₄ := onward w₃ d a₃ h₃
  have h₅ := onward (wheel w₃) d (RimPhase.fringe_roll a₃) h₄
  rwa [five_roll,five_roll,five_tick] at h₅

theorem reflected (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z) :
    feasible (cut G v) Y Z ρ ↔ feasible (cut G v) Y Z (opposite ρ) := by
  refine ⟨reverse w d a,fun h => ?_⟩
  simpa only [show opposite (opposite ρ) = ρ from by
    funext i; simp [opposite]] using reverse w d a h

theorem unequal (ρ : Seat → Bool) : ρ ≠ opposite ρ := by
  intro k
  have h := congrFun k .p
  simp [opposite] at h

end Xinghan.Joint.PhaseSteps
