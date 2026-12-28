import FourteenInsideSplitHalf

/-! 接回一般四色问题中的删心盘。外圈第三点和非空方向组都有来源。若整盘无出口，任一外沿取样、任一非空方向组均满足下列限制。 -/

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

def necessary (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) :=
  2 ≤ mass G l Y Z ρ ∧
  (∃ i x y, G.edge x y ∧ interior Y Z x ∧
    splitAt (grid G l Y Z ρ) (mass G l Y Z ρ) i x ∧ quiet (grid G l Y Z ρ) (mass G l Y Z ρ) i y) ∧
  (narrow G l Y Z ρ → ∃ j : Int, mass G l Y Z ρ = 2 * j)

theorem required (w : Completion.scene G s v Y fs) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) (s.erase v) Y Z ρ) :
    necessary (cut G v) (s.erase v) Y Z ρ := by
  have n : Supports (cut G v) (s.erase v) := cut_support w.supp
  have f := w.shortest.1
  refine ⟨twice n w.wheel d a m f,TenSlices.diffuse n w.wheel d a m f,fun r => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,e,_⟩ := half n w.wheel d a m f r
  exact ⟨_,e.symm⟩

theorem real (w : Completion.scene G s v Y fs) (d : ¬DoubleUse G v) :
    ∃ Z ρ, fringe (cut G v) Y Z ∧ 0 < mass (cut G v) (s.erase v) Y Z ρ ∧
      necessary (cut G v) (s.erase v) Y Z ρ := by
  obtain ⟨Z,a⟩ := choose w.shortest.1
  obtain ⟨ρ,m⟩ := start w a
  exact ⟨Z,ρ,a,m,required w d a m⟩

theorem exit (w : Completion.scene G s v Y fs)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) (s.erase v) Y Z ρ)
    (h : ¬necessary (cut G v) (s.erase v) Y Z ρ) : DoubleUse G v :=
  Classical.byContradiction fun d => h (required w d a m)

end Xinghan.Joint.InsideSplit
