import FourteenCrossGateWeight

/-! 同一份实现的两种读数不能分别任取到半数。 -/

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

theorem joint (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (b : sample (cut G v) l Y Z ρ i p q) :
    let L := tally (cut G v) l Y Z ρ i (left (pair p q))
    let R := tally (cut G v) l Y Z ρ i (right (pair p q))
    let N := mass (cut G v) l Y Z ρ
    (2 * L + R ≤ N + 1) ∧ (L + 2 * R ≤ N + 1) := by
  have g := capacity n w d a s (into b)
  have e := capacity n w d a s (out b)
  have k := weight n.1 b
  dsimp only
  constructor <;> omega

theorem lower (b : sample G l Y Z ρ i p q) (u : B p q) :
    1 ≤ tally G l Y Z ρ i B :=
  (PulseMass.occurs _ _ _ _ _ _).mpr ⟨p,b.1,q,b.2.1,b.2.2,u⟩

theorem twice (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (u : B p q) (z : B r t) (e : ¬(p = r ∧ q = t)) :
    2 ≤ tally G l Y Z ρ i B :=
  TinyFiber.lower (C := fun x y => p = x ∧ q = y) b c u z ⟨rfl,rfl⟩ e

theorem single (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : mass (cut G v) l Y Z ρ < 4)
    (b : sample (cut G v) l Y Z ρ i p q) (c : sample (cut G v) l Y Z ρ i r t)
    (e : star (pair p q) r t) : p = r ∧ q = t := by
  apply Classical.byContradiction
  intro z
  have j := joint n w d a s b
  dsimp only at j
  rcases e with l₀|r₀
  · have u := twice b c (B := left (pair p q)) (reflL _) l₀ z
    have v := lower b (B := right (pair p q)) (reflR _)
    omega
  have u := twice b c (B := right (pair p q)) (reflR _) r₀ z
  have v := lower b (B := left (pair p q)) (reflL _)
  omega

end Xinghan.Joint.CrossGate
