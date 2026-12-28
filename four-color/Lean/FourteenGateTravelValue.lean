import FourteenGateExactResult

/-! 逐步传递整类读数，允许下一帧采用任意相容的实现。 -/

namespace Xinghan.Joint.GateTravel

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

open PulseMass (live count)
open SignedSum (mark acc)
variable {B C : (V → Bool) → (V → Bool) → Prop}

open Xinghan.Shadow (Ink)
open Xinghan.Ten (outer integer_lift)
open Xinghan.Flux (Surface)
open EqualEvents (decode)
open PhaseMass (mass move)
open RimPhase (track)
open SharedTruth (date)
variable {F H : Time → V → Color}

open ReturnGate (atLayer)
open Xinghan.Fixed (cube_nodup)
variable {k : Nat}

open ReturnMass (tally go tone)
open ReturnGate (first second)

open CrossGate (left right star)

open ReturnGate (forward)
variable {f' g' : V → Color}

theorem reverse (h : forward f g) (k : forward f' g') (e : first g g') : second f f' := by
  intro x
  exact ⟨(h x).1.trans ((e x).2.trans (k x).1.symm),
    (h x).2.trans ((e x).1.trans (k x).2.symm)⟩

theorem equiv (h : forward f g) (k : forward f' g') :
    second f f' ↔ first g g' := ⟨ReturnGate.transfer h k,reverse h k⟩

theorem where_eq (h : ∀ p q, sample G l Y Z ρ i p q → (B p q ↔ C p q)) :
    tally G l Y Z ρ i B = tally G l Y Z ρ i C := by
  unfold tally count
  refine SignedSum.change fun p e => SignedSum.change fun q k => ?_
  by_cases t : live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q
  · rw [h _ _ ⟨e,k,t⟩]
  simp [t]

theorem value (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (i : Time) (h : forward f g) :
    tally (cut G v) l Y Z ρ i (right f) = tally (cut G v) l Y Z ρ (atLayer i 1) (left g) := by
  rw [← ReturnMass.pullback n w d a ρ i 1 (left g)]
  apply where_eq
  intro p q b
  exact equiv h ((ReturnMass.script n w d a b).pass 0)

theorem shift (i : Time) (k : Nat) :
    atLayer (atLayer i k) 1 = atLayer i (k+1) := by
  simp only [atLayer,date,Fin.ext_iff,Fin.val_add]
  omega

theorem kstep (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (i : Time) (k : Nat) (h : forward f g) :
    tally (cut G v) l Y Z ρ (atLayer i k) (right f) =
      tally (cut G v) l Y Z ρ (atLayer i (k+1)) (left g) := by
  rw [value n w d a ρ _ h,shift]

end Xinghan.Joint.GateTravel
