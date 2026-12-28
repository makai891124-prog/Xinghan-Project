import FourteenPhaseStepsSigns

/-! 相邻外边的第三点若有边相连，五位标定相同。隔位两条外边的第三点有边相连时，两位必相反。 -/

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

theorem skip_once (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (i : Seat) (n : i ≠ .q) (m : i ≠ .s)
    (e : (cut G v).edge (Z i) (Z (next (next i)))) :
    ρ i ≠ ρ (next (next i)) := by
  have k := edge a h e
  have f := edge a (reverse w d a h) e
  unfold opposite at f
  intro z
  rw [← z] at k f
  generalize ρ i = x at k f
  cases i <;> cases x <;> simp [code,next] at k f n m

theorem skip (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (i : Seat)
    (e : (cut G v).edge (Z i) (Z (next (next i)))) :
    ρ i ≠ ρ (next (next i)) := by
  have b := onward w d a h
  have c := RimPhase.fringe_roll a
  by_cases k : i = .q
  · subst i
    have s := skip_once (wheel w) d c b .t (fun u => Seat.noConfusion u)
      (fun u => Seat.noConfusion u) e
    simpa [tick,atSeat,next] using s
  by_cases j : i = .s
  · subst i
    have f := onward (wheel w) d c b
    have s := skip_once (wheel (wheel w)) d (RimPhase.fringe_roll c) f .t
      (fun u => Seat.noConfusion u) (fun u => Seat.noConfusion u) e
    simpa [tick,atSeat,next] using s
  exact skip_once w d a h i k j e

theorem phase_again (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : fringe (cut G v) Y Z)
    (h : feasible (cut G v) Y Z ρ) (u : feasible (cut G v) Y Z τ)
    (e : (cut G v).edge (Z i₁) (Z i₂)) :
    ρ i₁ = τ i₁ ↔ ρ i₂ = τ i₂ := by
  have k (i j : Seat) : j = i ∨ j = next i ∨ i = next j ∨
      j = next (next i) ∨ i = next (next j) := by
    cases i <;> cases j <;> simp [next]
  rcases k i₁ i₂ with c|c|c|c|c
  · rw [c]
  · subst i₂
    rw [neighbor w d a h i₁ e,neighbor w d a u i₁ e]
  · subst i₁
    rw [neighbor w d a h i₂ ((cut G v).symm e),neighbor w d a u i₂ ((cut G v).symm e)]
  · subst i₂
    rw [SquareTurn.off (skip w d a h i₁ e),SquareTurn.off (skip w d a u i₁ e)]
    simp
  subst i₁
  rw [SquareTurn.off (skip w d a h i₂ ((cut G v).symm e)),
    SquareTurn.off (skip w d a u i₂ ((cut G v).symm e))]
  simp

end Xinghan.Joint.PhaseSteps
