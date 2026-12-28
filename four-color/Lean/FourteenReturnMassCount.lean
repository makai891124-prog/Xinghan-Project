import FourteenReturnMassFilm

/-! 带筛选条件的计数随指定交接单调。保留整对报告上的条件。 -/

namespace Xinghan.Joint.ReturnMass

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

noncomputable def tally (G : Graph V) (l : List V) (Y Z : Seat → V)
    (ρ : Seat → Bool) (i : Time) (B : (V → Bool) → (V → Bool) → Prop) :=
  count G l (frame Y i) (frame Z i) (TenSlices.signs ρ i) B

theorem send (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z)
    (h : ∀ p q, sample (cut G v) l Y Z ρ (atLayer i k) p q →
      B p q → C q (move (cut G v) l (frame Y (atLayer i k)) q p)) :
    tally (cut G v) l Y Z ρ (atLayer i k) B ≤ tally (cut G v) l Y Z ρ (atLayer i (k+1)) C := by
  unfold tally count
  rw [SignedSum.exchange (switchCube l) (switchCube l)]
  refine PhaseMass.mono fun q j => ?_
  have u := IndependentFields.reindex (cube_nodup n.1)
    (PhaseMass.twice (cut G v) l (frame Y (atLayer i k)) q)
    (fun _ => PhaseMass.inside (cut G v) (frame Y (atLayer i k)) q)
  rw [← u (fun r => mark (live (cut G v) (frame Y (atLayer i (k+1))) (frame Z (atLayer i (k+1)))
    (TenSlices.signs ρ (atLayer i (k+1))) q r ∧ C q r))]
  refine PhaseMass.mono fun p j₀ => PhaseMass.up ?_
  rintro ⟨b,g⟩
  have t : sample (cut G v) l Y Z ρ (atLayer i k) p q := ⟨j₀,j,b⟩
  exact ⟨(single n w d a t).1.2.2,h p q t g⟩

theorem many (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (i : Time) (k : Nat)
    (h : ∀ p q, sample (cut G v) l Y Z ρ i p q → B p q →
      let z := go (cut G v) l Y i p q k
      C z.1 z.2) :
    tally (cut G v) l Y Z ρ i B ≤ tally (cut G v) l Y Z ρ (atLayer i k) C := by
  induction k generalizing C with
  | zero =>
    rw [ReturnGate.zero]
    unfold tally count
    refine PhaseMass.mono fun p j => PhaseMass.mono fun q j₀ => PhaseMass.up ?_
    rintro ⟨b,f⟩
    exact ⟨b,h p q ⟨j,j₀,b⟩ f⟩
  | succ k ih =>
    exact Int.le_trans
      (ih (C := fun p q => C q (move (cut G v) l (frame Y (atLayer i k)) q p)) h)
      (send n w d a (fun _ _ _ e => e))

end Xinghan.Joint.ReturnMass
