import FourteenSolidTimesBoth

/-! 将每份实现上的定值写回十层联合表，并沿三个颜色传递。 -/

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

theorem full (k : ∀ p q, sample G l Y Z ρ i p q → pair p q x = α) :
    grid G l Y Z ρ i x α = TenSlices.size G l Y Z ρ i := by
  let B := fun p q => pair p q x = α
  have u := PulseMass.diff G l (frame Y i) (frame Z i) (TenSlices.signs ρ i) B
  have z : PulseMass.count G l (frame Y i) (frame Z i) (TenSlices.signs ρ i) (fun p q => ¬B p q) = 0 := by
    apply SignedSum.zero
    intro p d
    apply SignedSum.zero
    intro q j
    have a : ¬(PulseMass.live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q ∧ ¬B p q) :=
      fun e => e.2 (k p q ⟨d,j,e.1⟩)
    exact ite_eq_right a
  rw [z,Int.add_zero] at u
  exact u

theorem ends (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < N)
    (h : window (cut G v) l Y Z ρ N x y z i) :
    grid (cut G v) l Y Z ρ (i+2) y cD = mass (cut G v) l Y Z ρ ∧
    grid (cut G v) l Y Z ρ i z cC = mass (cut G v) l Y Z ρ := by
  constructor
  · rw [← Ten.two_ticks,← TenSlices.uniform n w d a ρ (i+1+1)]
    apply full
    intro p q k
    exact at_right m h (SharedTruth.step n w d a k).1 k
  rw [← TenSlices.uniform n w d a ρ i]
  apply full
  intro p q k
  obtain ⟨_,g⟩ := FourBeat.before n w d a k
  exact at_left m h g k

def block (A : Time → V → Color → Int) (N : Int) (x : V) (i : Time) :=
  A i x cD = N ∧ A (i+1) x cB = N ∧ A (i+2) x cC = N

theorem propagate {A : Time → V → Color → Int} (a : table G Y N A)
    (h : A i x cD = N) : block A N x i :=
  ⟨h,(a.start i x).symm.trans h,(PulseField.delayed a i x).symm.trans h⟩

end Xinghan.Joint.SolidTimes
