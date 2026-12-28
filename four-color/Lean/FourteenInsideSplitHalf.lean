import FourteenInsideSplitOdd

/-! 定位到同一位置的精确两分。若各个内部观测只有两种可能读数，则必须有一格恰好对半，两个颜色的整图实现数相等。 -/

namespace Xinghan.Joint.InsideSplit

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

def narrow (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) :=
  ∀ i x, x ∈ l → interior Y Z x → ∃ c d, ∀ e, option G l Y Z ρ i x e → (e = c ∨ e = d)

theorem fork (a : table G Y N A) (e : splitAt A N i₀ x)
    (k : ∀ b, 0 < A i₀ x b → b = c₁ ∨ b = c₂) :
    c₁ ≠ c₂ ∧ 2 * A i₀ x c₁ = N ∧ 2 * A i₀ x c₂ = N := by
  have h (c) (u : c ≠ c₁) (v : c ≠ c₂) : A i₀ x c = 0 := by
    have z : ¬0 < A i₀ x c := fun m => (k c m).elim u v
    have y := a.nn i₀ x c
    omega
  have u := h cA
  have v := h cB
  have w := h cC
  have h₀ := h cD
  have m := a.sum i₀ x
  have t := a.pos
  have g₁ := e c₁
  have g₂ := e c₂
  have ab : cA ≠ cB := by decide
  have ac : cA ≠ cC := by decide
  have ad : cA ≠ cD := by decide
  have bc : cB ≠ cC := by decide
  have bd : cB ≠ cD := by decide
  have cd : cC ≠ cD := by decide
  have i := PulseField.colors c₁
  have j := PulseField.colors c₂
  grind only

theorem half (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) (r : narrow (cut G v) l Y Z ρ) :
    ∃ i x, x ∈ l ∧ interior Y Z x ∧ ∃ c b, c ≠ b ∧
      2 * grid (cut G v) l Y Z ρ i x c = mass (cut G v) l Y Z ρ ∧
      2 * grid (cut G v) l Y Z ρ i x b = mass (cut G v) l Y Z ρ := by
  obtain ⟨i,x,y,e,t,k,_⟩ := TenSlices.diffuse n w d a m s
  have j := (n.2 x y e).1
  obtain ⟨b,c,g⟩ := r i x j t
  exact ⟨i,x,j,t,b,c,fork (TenSlices.assemble n w d a m) k
    (fun r h => g r ((seen _ _ _ _ _ _ _ _).mp h))⟩

theorem odd_exit (n : Supports (cut G v) l) (w : Wheel G v Y)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) (r : narrow (cut G v) l Y Z ρ)
    (odd : ∀ j, mass (cut G v) l Y Z ρ ≠ 2 * j) : DoubleUse G v := by
  refine Classical.byContradiction fun d => ?_
  obtain ⟨_,_,_,_,_,_,_,e,_⟩ := half n w d a m s r
  exact odd _ e.symm

end Xinghan.Joint.InsideSplit
