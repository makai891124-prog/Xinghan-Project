import FourteenPhaseMassMove

/-! 在任意给定的五位报告上计重，不能把不同的内部实现合并。每一行的同步传送在计数上给出单调性。 -/

namespace Xinghan.Joint.PhaseMass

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

noncomputable def mass (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) :=
  acc (switchCube l) (fun p => acc (switchCube l) fun q =>
    mark (state G Y p q ∧ phase Z p q = ρ))

theorem mono (h : ∀ x ∈ P₃, F' x ≤ H' x) : acc P₃ F' ≤ acc P₃ H' := by
  induction P₃ with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have m := ih (fun y a => h y (List.mem_cons_of_mem _ a))
    exact Int.add_le_add (h x List.mem_cons_self) m

theorem up {A B : Prop} (k : A → B) : mark A ≤ mark B := by
  by_cases h : A
  · simp [mark,h,k h]
  rw [show mark A = 0 from by simp [mark,h]]
  exact SignedSum.marked _

theorem forward (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) :
    mass (cut G v) l Y Z ρ ≤ mass (cut G v) l (roll Y) (roll Z) (tick ρ) := by
  unfold mass
  rw [SignedSum.exchange (switchCube l) (switchCube l)]
  refine mono fun q j => ?_
  have u := IndependentFields.reindex (cube_nodup n.1) (twice (cut G v) l Y q)
    (fun _ => inside (cut G v) Y q)
  rw [← u (fun r => mark (state (cut G v) (roll Y) q r ∧ phase (roll Z) q r = tick ρ))]
  refine mono fun p _ => up ?_
  rintro ⟨b,rfl⟩
  obtain ⟨e,f⟩ := same n w d b j
  exact ⟨e,RimPhase.step a b f⟩

theorem half (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) :
    mass (cut G v) l Y Z ρ ≤ mass (cut G v) l Y Z (opposite ρ) := by
  have h₁ := forward n w d a ρ
  have a₁ := RimPhase.fringe_roll a
  have w₁ := PhaseSteps.wheel w
  have h₂ := forward n w₁ d a₁ (tick ρ)
  have a₂ := RimPhase.fringe_roll a₁
  have w₂ := PhaseSteps.wheel w₁
  have h₃ := forward n w₂ d a₂ (tick (tick ρ))
  have a₃ := RimPhase.fringe_roll a₂
  have w₃ := PhaseSteps.wheel w₂
  have h₄ := forward n w₃ d a₃ (tick (tick (tick ρ)))
  have h₅ := forward n (PhaseSteps.wheel w₃) d (RimPhase.fringe_roll a₃)
    (tick (tick (tick (tick ρ))))
  rw [PhaseSteps.five_roll,PhaseSteps.five_roll,PhaseSteps.five_tick] at h₅
  exact Int.le_trans h₁ (Int.le_trans h₂ (Int.le_trans h₃ (Int.le_trans h₄ h₅)))

theorem equal (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) :
    mass (cut G v) l Y Z ρ = mass (cut G v) l Y Z (opposite ρ) := by
  refine Int.le_antisymm (half n w d a ρ) ?_
  simpa only [show opposite (opposite ρ) = ρ from by funext i; simp [opposite]]
    using half n w d a (opposite ρ)

end Xinghan.Joint.PhaseMass
