import FourteenHalfGateToggle

/-! 正好占半的读数产生的两批轨迹途中也不能共享任一入端。 -/

namespace Xinghan.Joint.HalfGate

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

open ReturnGate (Film run forward)
variable {T U : Film V}

theorem forbid (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (b : sample (cut G v) l Y Z ρ i p q) (c : sample (cut G v) l Y Z ρ i r t)
    (z : k ≤ 10) (e : first (orbit (cut G v) l Y i p q k) (orbit (cut G v) l Y i r t k))
    (m : first f (pair p q)) : first f (pair r t) := by
  apply (toggle n w d a s h c).mpr
  intro u
  exact blocked s (ReturnMass.script n w d a b) (ReturnMass.script n w d a c) z e
    (fun x => ⟨(m x).1.symm.trans (u x).1,(m x).2.symm.trans (u x).2⟩)

theorem reflectL (e : first f g) : first g f :=
  fun x => ⟨(e x).1.symm,(e x).2.symm⟩

theorem meeting (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (b : sample (cut G v) l Y Z ρ i p q) (c : sample (cut G v) l Y Z ρ i r t)
    (z : k ≤ 10) (e : first (orbit (cut G v) l Y i p q k) (orbit (cut G v) l Y i r t k)) :
    first f (pair p q) ↔ first f (pair r t) :=
  ⟨forbid n w d a s h b c z e,forbid n w d a s h c b z (reflectL e)⟩

theorem either (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (b : sample (cut G v) l Y Z ρ i p q) (c : sample (cut G v) l Y Z ρ i r t)
    (z : k < 10)
    (e : first (orbit (cut G v) l Y i p q k) (orbit (cut G v) l Y i r t k) ∨
      second (orbit (cut G v) l Y i p q k) (orbit (cut G v) l Y i r t k)) :
    first f (pair p q) ↔ first f (pair r t) := by
  rcases e with e|e
  · exact meeting n w d a s h b c (Nat.le_of_lt z) e
  exact meeting n w d a s h b c (k := k+1) z
    (ReturnGate.transfer ((ReturnMass.script n w d a b).pass k)
      ((ReturnMass.script n w d a c).pass k) e)

end Xinghan.Joint.HalfGate
