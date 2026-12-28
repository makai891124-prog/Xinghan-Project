import FourteenReturnMassCount

/-! 若同组任两份至少有一种交界读数相同，这一批至多占整组的一半。 -/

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

def intersecting (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (B : (V → Bool) → (V → Bool) → Prop) :=
  ∀ p q r t, sample G l Y Z ρ i p q → sample G l Y Z ρ i r t → B p q → B r t →
    ReturnGate.first (pair p q) (pair r t) ∨ ReturnGate.second (pair p q) (pair r t)

theorem half (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : intersecting (cut G v) l Y Z ρ i B) :
    2 * tally (cut G v) l Y Z ρ i B ≤ mass (cut G v) l Y Z ρ := by
  have u : tally (cut G v) l Y Z ρ i B ≤
      tally (cut G v) l Y Z ρ (atLayer i 10) (fun p q => ¬B p q) := by
    apply many n w d a
    intro p q b k _ g
    have c := valid n w d a b 10
    rw [ReturnGate.ten] at c
    have f := open_ten n w d a s b
    exact (h _ _ _ _ b c k g).elim f.1 f.2
  rw [ReturnGate.ten] at u
  have e : tally (cut G v) l Y Z ρ i B + tally (cut G v) l Y Z ρ i (fun p q => ¬B p q) =
      mass (cut G v) l Y Z ρ :=
    (PulseMass.diff _ _ _ _ _ B).trans (TenSlices.uniform n w d a ρ i)
  omega

theorem pullback (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (ρ : Seat → Bool) (i : Time) (k : Nat)
    (B : (V → Bool) → (V → Bool) → Prop) :
    tally (cut G v) l Y Z ρ i (fun p q =>
      let u := go (cut G v) l Y i p q k
      B u.1 u.2) = tally (cut G v) l Y Z ρ (atLayer i k) B := by
  let D := fun p q => B (go (cut G v) l Y i p q k).1 (go (cut G v) l Y i p q k).2
  have h := many (ρ := ρ) (B := D) (C := B) n w d a i k (fun _ _ _ m => m)
  have g := many (ρ := ρ) (B := fun p q => ¬D p q) (C := fun p q => ¬B p q)
    n w d a i k (fun _ _ _ m => m)
  have e : tally (cut G v) l Y Z ρ i D + tally (cut G v) l Y Z ρ i (fun p q => ¬D p q) =
      mass (cut G v) l Y Z ρ :=
    (PulseMass.diff _ _ _ _ _ D).trans (TenSlices.uniform n w d a ρ i)
  have f : tally (cut G v) l Y Z ρ (atLayer i k) B +
      tally (cut G v) l Y Z ρ (atLayer i k) (fun p q => ¬B p q) = mass (cut G v) l Y Z ρ :=
    (PulseMass.diff _ _ _ _ _ B).trans (TenSlices.uniform n w d a ρ _)
  change tally (cut G v) l Y Z ρ i D = _
  omega

end Xinghan.Joint.ReturnMass
