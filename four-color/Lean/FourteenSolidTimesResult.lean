import FourteenSolidTimesFull

/-! 同一邻点在两个相邻窗口中出现时，余下七层全部定色。 -/

namespace Xinghan.Joint.SolidTimes

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

open ColorPatch (port pinned anchored rim)

open TwinAnchor (window)
open HalfWindow (hole)
open PulseField (heavy)
open PhaseMass (mass)

variable {A : Time → V → Color → Int}

theorem spare (a : table G Y N A) (b : A i x cC = N) (c : A (i+2) x cD = N) :
    A (i+1) x cA = N := by
  have d := a.sum i x
  have e := a.sum (i+1) x
  have f := a.sum (i+2) x
  have g := a.nn i x cA
  have h := a.nn i x cB
  have k := a.nn i x cD
  have m := a.nn (i+2) x cA
  have u := a.nn (i+2) x cB
  have v := a.nn (i+2) x cC
  have w := a.start i x
  have q := a.second i x
  have r := PulseField.nextTwo a i x
  omega

theorem two (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) l Y Z ρ)
    (h : window (cut G v) l Y Z ρ (mass (cut G v) l Y Z ρ) x y z i)
    (k : window (cut G v) l Y Z ρ (mass (cut G v) l Y Z ρ) x u y j) (t : j+2 = i) :
    let A := grid (cut G v) l Y Z ρ
    let N := mass (cut G v) l Y Z ρ
    block A N y (i+2) ∧ A (i+2+2+1) y cA = N ∧ block A N y (i+2+2+2) := by
  have b := TenSlices.assemble n w d a m
  have e := propagate b (ends n w d a m h).1
  have f := (ends n w d a m k).2
  have g : i+2+2+2+2 = j := by rw [← t,SoloClock.returns]
  rw [← g,← PulseField.delayed b] at f
  exact ⟨e,spare b e.2.2 f,propagate b f⟩

end Xinghan.Joint.SolidTimes
