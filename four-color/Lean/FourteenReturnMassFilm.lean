import FourteenReturnGateResult

/-! 把真实交接逐步叠起来，沿用每个物理顶点本来的身份。 -/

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

abbrev Reports (V : Type) := (V → Bool) × (V → Bool)

noncomputable def go (G : Graph V) (l : List V) (Y : Seat → V) (i : Time)
    (p q : V → Bool) : Nat → Reports V
  | 0 => (p,q)
  | n+1 =>
    let v := go G l Y i p q n
    (v.2, move G l (frame Y (atLayer i n)) v.2 v.1)

def tone (b : Reports V) := pair b.1 b.2

theorem single (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ (atLayer i k) p q) :
    let r := move (cut G v) l (frame Y (atLayer i k)) q p
    sample (cut G v) l Y Z ρ (atLayer i (k+1)) q r ∧ track p q r := by
  rw [ReturnGate.next i k] at b ⊢
  exact SharedTruth.step n w d a b

theorem valid (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i p q) (k : Nat) :
    let u := go (cut G v) l Y i p q k
    sample (cut G v) l Y Z ρ (atLayer i k) u.1 u.2 := by
  induction k with
  | zero =>
    rw [ReturnGate.zero]
    exact b
  | succ k ih => exact (single n w d a ih).1

theorem script (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ i p q) :
    ReturnGate.run (cut G v) Y i (fun k => tone (go (cut G v) l Y i p q k)) := by
  refine ⟨fun k => DiamondRead.proper (valid n w d a b k).2.2.1.ok,
    fun k => ReturnGate.boundary (valid n w d a b k),?_⟩
  intro k x
  exact PulseMass.links (single n w d a (valid n w d a b k)).2 x

theorem open_ten (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q) :
    let g := tone (go (cut G v) l Y i p q 10)
    ¬ReturnGate.first (pair p q) g ∧ ¬ReturnGate.second (pair p q) g :=
  ReturnGate.both s (script n w d a b)

end Xinghan.Joint.ReturnMass
