import FourteenReturnMassResult

/-! 只换第一帧。两个实现即使在下一帧走不同的路，交界处仍能用同一份读数拼接。 -/

namespace Xinghan.Joint.CrossGate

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
variable {T : ReturnGate.Film V}

def replace (f : V → Color) (T : ReturnGate.Film V) : ReturnGate.Film V
  | 0 => f
  | k + 1 => T (k+1)

theorem start (b : sample G l Y Z ρ i p q) (a : ReturnGate.run G Y i T)
    (h : second (pair p q) (T 0)) :
    ReturnGate.run G Y i (replace (pair p q) T) := by
  constructor
  · rintro (_|n)
    · exact DiamondRead.proper b.2.2.1.ok
    exact a.valid (n+1)
  · rintro (_|n) j
    · rw [ReturnGate.zero]
      exact ReturnGate.boundary b j
    exact a.outerAt (n+1) j
  rintro (_|n) x
  · exact ⟨(h x).1.trans (a.pass 0 x).1,(h x).2.trans (a.pass 0 x).2⟩
  exact a.pass (n+1) x

theorem ban (s : Surface G.edge Y fs) (b : sample G l Y Z ρ i p q)
    (a : ReturnGate.run G Y i T) (h : second (pair p q) (T 0)) :
    ¬first (pair p q) (T 10) :=
  ReturnGate.no_first s (start b a h)

theorem sep (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q) (c : sample (cut G v) l Y Z ρ i r t)
    (h : second (pair p q) (pair r t)) :
    ¬first (pair p q) (tone (go (cut G v) l Y i r t 10)) :=
  ban s b (ReturnMass.script n w d a c) h

end Xinghan.Joint.CrossGate
