import FourteenPulseFieldBalance

/-! 必有一条出自非零环绕面的边，两端的同一三时刻窗口都失去严格多数。至少一端的四种颜色全部不过半。 -/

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

def onEdge (A : Time → V → Color → Int) (N : Int) (x y : V) :=
  ∃ i, quiet A N i x ∧ quiet A N i y ∧ splitAt A N i x

theorem orient (e : G.edge x y) (k : lost A N x y) :
    ∃ u w, G.edge u w ∧ onEdge A N u w := by
  obtain ⟨i,g,h,k|k⟩ := k
  · exact ⟨x,y,e,i,g,h,k⟩
  exact ⟨y,x,G.symm e,i,h,g,k⟩

theorem witness (a : table G Y N A) (s : Surface G.edge Y fs) :
    ∃ x y, G.edge x y ∧ onEdge A N x y := by
  obtain ⟨⟨x,y,z⟩,g,e⟩ := crooked a s
  have m : tri G x y z := s.1 _ g
  rcases locate a m e with h|h|h
  · exact orient m.1 h
  · exact orient m.2.1 h
  exact orient m.2.2 h

theorem third (a : table G Y N A) (k : splitAt A N i₀ x)
    (odd : ∀ n : Int, N ≠ 2 * n) (c d : Color) :
    ∃ e, e ≠ c ∧ e ≠ d ∧ 0 < A i₀ x e := by
  have u (z) : 2 * A i₀ x z < N := by
    have h := k z
    have t := odd (A i₀ x z)
    omega
  refine Classical.byContradiction fun m => ?_
  have h (z : Color) (s : z ≠ c) (t : z ≠ d) : A i₀ x z = 0 := by
    have g : ¬ 0 < A i₀ x z := fun l => m ⟨z,s,t,l⟩
    have p := a.nn i₀ x z
    omega
  have p := a.sum i₀ x
  have aa := u cA
  have bb := u cB
  have cc := u cC
  have dd := u cD
  have e₀ := h cA
  have e₁ := h cB
  have e₂ := h cC
  have e₃ := h cD
  have ab : cA ≠ cB := by decide
  have ac : cA ≠ cC := by decide
  have ad : cA ≠ cD := by decide
  have bc : cB ≠ cC := by decide
  have bd : cB ≠ cD := by decide
  have cd : cC ≠ cD := by decide
  grind only

end Xinghan.Joint.PulseField
