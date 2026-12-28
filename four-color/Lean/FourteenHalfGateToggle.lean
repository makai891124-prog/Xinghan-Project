import FourteenHalfGateSwap

/-! 在有限的实现集合上，互斥且总量用尽就给出逐份互补。 -/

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

theorem disjoint (h : ∀ p q, sample G l Y Z ρ i p q → B p q → ¬C p q)
    (k : tally G l Y Z ρ i B + tally G l Y Z ρ i C =
      mass G l (frame Y i) (frame Z i) (TenSlices.signs ρ i))
    (b : sample G l Y Z ρ i p q) : B p q ↔ ¬C p q := by
  refine ⟨h _ _ b,fun t => Classical.byContradiction fun j => ?_⟩
  let D := fun p q => ¬B p q
  have c : tally G l Y Z ρ i (fun p q => D p q ∧ C p q) = tally G l Y Z ρ i C :=
    GateTravel.where_eq fun _ _ a =>
      ⟨And.right,fun z => ⟨fun r => h _ _ a r z,z⟩⟩
  have e : tally G l Y Z ρ i (fun p q => D p q ∧ C p q) +
      tally G l Y Z ρ i (fun p q => D p q ∧ ¬C p q) = tally G l Y Z ρ i D :=
    TinyFiber.separate _ _ _ _ _ D C
  have u := CrossGate.lower b (B := fun p q => D p q ∧ ¬C p q) ⟨j,t⟩
  have r : tally G l Y Z ρ i B + tally G l Y Z ρ i D =
      mass G l (frame Y i) (frame Z i) (TenSlices.signs ρ i) :=
    PulseMass.diff _ _ _ _ _ B
  omega

noncomputable def orbit (G : Graph V) (l : List V) (Y : Seat → V) (i : Time)
    (p q : V → Bool) : Film V := fun k => tone (go G l Y i p q k)

theorem toggle (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (b : sample (cut G v) l Y Z ρ i p q) :
    first f (pair p q) ↔ ¬first f (orbit (cut G v) l Y i p q 10) := by
  let C := fun r t => first f (orbit (cut G v) l Y i r t 10)
  have k : tally (cut G v) l Y Z ρ i C = tally (cut G v) l Y Z ρ i (left f) := by
    have u := ReturnMass.pullback n w d a ρ i 10 (left f)
    rw [ReturnGate.ten] at u
    exact u
  apply disjoint (B := left f) (C := C) _ _ b
  · intro r t m e g
    exact (ReturnMass.open_ten n w d a s m).1
      (fun x => ⟨(e x).1.symm.trans (g x).1,(e x).2.symm.trans (g x).2⟩)
  rw [k]
  have e : mass (cut G v) l (frame Y i) (frame Z i) (TenSlices.signs ρ i) =
      mass (cut G v) l Y Z ρ := TenSlices.uniform n w d a ρ i
  omega

end Xinghan.Joint.HalfGate
