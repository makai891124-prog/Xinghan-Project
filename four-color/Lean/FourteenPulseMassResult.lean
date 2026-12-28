import FourteenPulseMassCarry

/-! 外圈转两席后，原位的 B 恰好变成 D，原位的 C 恰好变成 B。在固定五位的每一组内部单独计数。 -/

namespace Xinghan.Joint.PulseMass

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

theorem links (e : track p q r) (x : V) :
    ((p x,q x) = cB ↔ (q x,r x) = cD) ∧ ((p x,q x) = cC ↔ (q x,r x) = cB) := by
  cases k : q x with
  | false => simp [cB,cC,cD]
  | true =>
    rw [e x k]
    cases p x <;> decide

theorem first (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (x : V) :
    cell (cut G v) l Y Z ρ x cB = cell (cut G v) l (roll Y) (roll Z) (tick ρ) x cD :=
  carry n w d a ρ fun _ _ _ e => (links e x).1

theorem second (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (x : V) :
    cell (cut G v) l Y Z ρ x cC = cell (cut G v) l (roll Y) (roll Z) (tick ρ) x cB :=
  carry n w d a ρ fun _ _ _ e => (links e x).2

theorem boundary (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (G : Graph V)
    (j : Seat) : cell G l Y Z ρ (Y j) cD = if j = .t then mass G l Y Z ρ else 0 := by
  rw [known (c₁ := (beyond .p j,beyond .r j)) l (fun _ _ e => RimShell.rim e.1 j)]
  cases j <;> simp [cD,TwinNumbers.beyond,SingleSeat.atOne,atSeat,next]

theorem outerPoint (a : fringe G Y Z) (l : List V) (ρ : Seat → Bool)
    (j : Seat) : cell G l Y Z ρ (Z j) (code j (ρ j)) = mass G l Y Z ρ := by
  have t (p q) (e : live G Y Z ρ p q) : (p (Z j),q (Z j)) = code j (ρ j) := by
    rw [PhaseSteps.read a e.1,e.2]
  rw [known l t,ite_eq_left rfl]

end Xinghan.Joint.PulseMass
