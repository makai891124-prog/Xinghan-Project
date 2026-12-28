import FourteenGateMarkCover

/-! 半组标签沿每一种许可的改道保持。按同一层的原始读数重看时，十步强制取反。 -/

namespace Xinghan.Joint.GateMark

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

open HalfGate (orbit reflectL)
open ReturnGate (forward)
variable {f' g' : V → Color} {T : ReturnGate.Film V}

theorem carry (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (c : present (cut G v) l Y Z ρ (atLayer i k) g)
    (z : k < 10) (e : forward g g') :
    label (cut G v) l Y Z ρ i f k g ↔ label (cut G v) l Y Z ρ i f (k+1) g' := by
  obtain ⟨p,q,b,rfl⟩ := onto n w d a i k c
  have u := ReturnGate.transfer ((ReturnMass.script n w d a b).pass k) e (CrossGate.reflR _)
  exact (read n w d a s h b (Nat.le_of_lt z) (CrossGate.reflL _)).trans
    (read n w d a s h b z u).symm

theorem same_size (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ) (z : k ≤ 10) :
    tally (cut G v) l Y Z ρ (atLayer i k)
      (fun p q => label (cut G v) l Y Z ρ i f k (pair p q)) =
      tally (cut G v) l Y Z ρ i (left f) := by
  rw [← ReturnMass.pullback n w d a ρ i k]
  exact GateTravel.where_eq (fun _ _ b => read n w d a s h b z (CrossGate.reflL _))

theorem opposite (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (c : present (cut G v) l Y Z ρ (atLayer i 10) g) :
    label (cut G v) l Y Z ρ i f 10 g ↔ ¬first f g := by
  obtain ⟨p,q,b,rfl⟩ := onto n w d a i 10 c
  exact (read n w d a s h b (Nat.le_refl _) (CrossGate.reflL _)).trans
    (HalfGate.toggle n w d a s h b)

theorem any_path (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (c : ∀ k ≤ 10, present (cut G v) l Y Z ρ (atLayer i k) (T k))
    (u : ∀ k < 10, forward (T k) (T (k+1))) : first f (T 0) ↔ ¬first f (T 10) := by
  have ind (k : Nat) (z : k ≤ 10) :
      first f (T 0) ↔ label (cut G v) l Y Z ρ i f k (T k) := by
    induction k with
    | zero =>
      have q := c 0 (by omega)
      rw [ReturnGate.zero] at q
      obtain ⟨p,q,b,e⟩ := q
      rw [← e]
      exact (read n w d a s h b (by omega : 0 ≤ 10) (CrossGate.reflL _)).symm
    | succ k ih =>
      exact (ih (by omega)).trans (carry n w d a s h (c k (by omega)) z (u k z))
  exact (ind 10 (Nat.le_refl _)).trans (opposite n w d a s h (c 10 (Nat.le_refl _)))

end Xinghan.Joint.GateMark
