import FourteenHalfWindowResult

/-! 交替中心的 AB 层共享同一个时间奇偶。两处 AB 读数或者同层，或者相距二层、四层中的一种。 -/

namespace Xinghan.Joint.TightSlots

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

open HalfWindow (half hole frequency)

theorem nextIndex (i : Time) : (i+1).val % 2 = 1 - i.val % 2 := by
  rw [Fin.val_add]
  change ((i.val+1)%10)%2 = _
  omega

theorem parity (a : table G Y N A) (r : alternating A N x) (i : Time) :
    ab A N x i ↔ ((i.val % 2 = 0 ∧ ab A N x 0) ∨ (i.val % 2 = 1 ∧ cd A N x 0)) := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have f : j.succ = (j.castSucc : Time)+1 := by
      apply Fin.ext
      rw [Fin.val_add]
      change j.val+1 = (j.val+1)%10
      omega
    rw [f,nextIndex,← (NearSplit.shift a r _).2]
    have n := NearSplit.separate (x := x) (i₀ := j.castSucc) a
    have p := NearSplit.separate (x := x) (i₀ := 0) a
    have k : j.castSucc.val % 2 = 0 ∨ j.castSucc.val % 2 = 1 := by omega
    have z := r j.castSucc
    have u := r 0
    grind only

theorem around (a : table G Y N A) (r : alternating A N x)
    (s : ab A N x i₀) (t : ab A N x j₀) :
    j₀ = i₀ ∨ j₀ = i₀+2 ∨ i₀ = j₀+2 ∨ j₀ = i₀+2+2 ∨ i₀ = j₀+2+2 := by
  have k : i₀.val % 2 = j₀.val % 2 := by
    have p := NearSplit.separate (x := x) (i₀ := 0) a
    rcases (parity a r _).mp s with ⟨i,m⟩|⟨i,m⟩ <;>
      rcases (parity a r _).mp t with ⟨j,n⟩|⟨j,n⟩ <;> grind only
  simp only [Fin.ext_iff,Fin.val_add,show ((2 : Time).val) = 2 from rfl]
  omega

theorem unequal (i : Time) : i+2 ≠ i ∧ i+2+2 ≠ i ∧ i+2+2+2 ≠ i ∧ i+2+2+2 ≠ i+2 := by
  simp only [Ne,Fin.ext_iff,Fin.val_add,show ((2 : Time).val) = 2 from rfl]
  omega

end Xinghan.Joint.TightSlots
