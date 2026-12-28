import FourteenRootSignalResult

/-! 把每个时刻、原顶点、当前相对颜色的实现数，放在同一张整数表中。跨时刻只要求两行的精确传递，不要求逐份十步复原。 -/

namespace Xinghan.Joint.PulseField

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

def cA : Color := (false,false)
def cB : Color := (true,true)
def cC : Color := (false,true)
def cD : Color := (true,false)

theorem colors (c : Color) : c = cA ∨ c = cB ∨ c = cC ∨ c = cD := by
  rcases c with ⟨x,y⟩
  cases x <;> cases y <;> decide

structure table (G : Graph V) (Y : Seat → V) (N : Int) (A : Time → V → Color → Int) : Prop where
  pos : 0 < N
  nn : ∀ i x c, 0 ≤ A i x c
  sum : ∀ i x, A i x cA + A i x cB + A i x cC + A i x cD = N
  separate : ∀ i x y, G.edge x y → ∀ c, A i x c + A i y c ≤ N
  start : ∀ i x, A i x cD = A (i+1) x cB
  second : ∀ i x, A i x cB = A (i+1) x cC
  boundary : ∀ j i, A i (Y j) cD = if outer j i then N else 0

theorem clash (a : table G Y N A) (i : Time) (x : V) (e : c₁ ≠ c₂) :
    A i x c₁ + A i x c₂ ≤ N := by
  have u := a.nn i x cA
  have v := a.nn i x cB
  have w := a.nn i x cC
  have n := a.nn i x cD
  have k := a.sum i x
  rcases colors c₁ with e₁|e₁|e₁|e₁ <;>
    rcases colors c₂ with e₂|e₂|e₂|e₂ <;> rw [e₁,e₂] at e ⊢ <;>
    first | exact False.elim (e rfl) | omega

theorem unique (a : table G Y N A) (h : N < 2 * A i₀ x c₁) (k : N ≤ 2 * A i₀ x c₂) :
    c₁ = c₂ := by
  refine Classical.byContradiction fun e => ?_
  have t := clash a i₀ x e
  omega

theorem delayed (a : table G Y N A) (i : Time) (x : V) :
    A i x cD = A (i+2) x cC := by
  rw [a.start,a.second,Ten.two_ticks]

theorem nextTwo (a : table G Y N A) (i : Time) (x : V) :
    A (i+1) x cD = A (i+2) x cB := by
  rw [a.start,Ten.two_ticks]

end Xinghan.Joint.PulseField
