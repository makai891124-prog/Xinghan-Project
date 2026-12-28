import FourteenTenSlicesInner

/-! 从任一有实现的联合方向组得到十层整数表。两类必要条件分别定位到整张面表的正负差和内层顶点的真实分歧。 -/

namespace Xinghan.Joint.TenSlices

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

theorem assemble (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ) :
    table (cut G v) Y (mass (cut G v) l Y Z ρ) (grid (cut G v) l Y Z ρ) where
  pos := m
  nn i x c := PulseMass.nonnegative _ _ _ _ _ _ _
  sum i x := (PulseMass.sum _ _ _ _ _ x).trans (uniform n w d a ρ i)
  separate i x y e c := Int.le_trans (PulseMass.exclusive _ _ _ _ e c)
    (Int.le_of_eq (uniform n w d a ρ i))
  start i x := (pass n w d a ρ i x).1
  second i x := (pass n w d a ρ i x).2
  boundary j i := by rw [edgeD,uniform n w d a]

theorem imbalance (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) :
    PulseField.peaks fs (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) 5 =
    2 + PulseField.peaks fs (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) (-5) :=
  PulseField.two (assemble n w d a m) s

theorem diffuse (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (s : Surface (cut G v).edge Y fs) :
    ∃ i x y, (cut G v).edge x y ∧ interior Y Z x ∧
      splitAt (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) i x ∧
      quiet (grid (cut G v) l Y Z ρ) (mass (cut G v) l Y Z ρ) i y := by
  obtain ⟨x,y,b,i,_,k,g⟩ := PulseField.witness (assemble n w d a m) s
  exact ⟨i,x,y,b,excluded a (uniform n w d a _ i) m g,g,k⟩

end Xinghan.Joint.TenSlices
