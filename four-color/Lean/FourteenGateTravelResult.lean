import FourteenGateTravelValue

/-! 相邻时刻读取同一批顶点，个数与交界处的容量限制都随之传递。 -/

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

theorem support (h : forward f g) : Two f cB cC = Two g cB cD := by
  funext x
  unfold Two
  rw [(h x).1,(h x).2,or_comm]

noncomputable def width (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (f : V → Color) :=
  tally G l Y Z ρ i (left f)

theorem adjacent (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q) (h : forward (pair p q) g) :
    let u := width (cut G v) l Y Z ρ i (pair p q)
    let v' := width (cut G v) l Y Z ρ (atLayer i 1) g
    let N := mass (cut G v) l Y Z ρ
    2 * u + v' ≤ N + 1 ∧ u + 2 * v' ≤ N + 1 := by
  have e := CrossGate.joint n w d a s b
  dsimp only at e
  rw [value n w d a ρ i h] at e
  exact e

theorem neighbor (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q) (h : forward (pair p q) g)
    (e : 2 * width (cut G v) l Y Z ρ i (pair p q) = mass (cut G v) l Y Z ρ) :
    width (cut G v) l Y Z ρ (atLayer i 1) g = 1 := by
  have j := (adjacent n w d a s b h).1
  have u := CrossGate.lower (B := right (pair p q)) b (CrossGate.reflR _)
  rw [value n w d a ρ _ h] at u
  unfold width at e j ⊢
  omega

theorem before (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q) (h : forward (pair p q) g)
    (e : 2 * width (cut G v) l Y Z ρ (atLayer i 1) g = mass (cut G v) l Y Z ρ) :
    width (cut G v) l Y Z ρ i (pair p q) = 1 := by
  have j := (adjacent n w d a s b h).2
  have u := CrossGate.lower (B := left (pair p q)) b (CrossGate.reflL _)
  unfold width at e j ⊢
  omega

end Xinghan.Joint.GateTravel
