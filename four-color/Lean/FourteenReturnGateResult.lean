import FourteenReturnGateIndex

/-! 两种不同的交界读数都无法在十步后复原。这一步不要求出现对半或交替。 -/

namespace Xinghan.Joint.ReturnGate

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

variable {T : Film V}

theorem line (a : run G Y i T) (h : first (T 0) (T 10)) :
    closed (fun j => T (offset i j)) := by
  intro j x
  have k := a.pass (offset i (j+1)) x
  rcases cases_offset i j with e|⟨b,c⟩
  · rw [e] at k
    exact ⟨k.1.symm,k.2.symm⟩
  rw [b] at k
  simp only [b,c]
  exact ⟨(h x).2.trans k.1.symm,(h x).1.trans k.2.symm⟩

theorem no_first (m : Surface G.edge Y fs) (a : run G Y i T) :
    ¬first (T 0) (T 10) := by
  intro h
  refine impossible m (fun j => a.valid (offset i j)) ?_ (line a h)
  intro j k
  simpa only [reach] using a.outerAt (offset i j) k

theorem later (a : run G Y (i+1) T) : run G Y i (fun n => T (n+1)) := by
  refine ⟨fun n => a.valid _,?_,fun n => a.pass _⟩
  intro n j
  have e : atLayer (i+1) (n+1) = atLayer i n := by
    unfold atLayer
    rw [SharedTruth.nextDay n]
    simp only [Fin.ext_iff,Fin.val_add]
    omega
  exact (a.outerAt (n+1) j).trans (by rw [e])

theorem no_second (m : Surface G.edge Y fs) (a : run G Y i T) :
    ¬second (T 0) (T 10) := by
  obtain ⟨j,rfl⟩ := SoloClock.prev i
  intro h
  exact no_first m (later a) (transfer (a.pass 0) (a.pass 10) h)

theorem both (m : Surface G.edge Y fs) (a : run G Y i T) :
    ¬first (T 0) (T 10) ∧ ¬second (T 0) (T 10) :=
  ⟨no_first m a,no_second m a⟩

end Xinghan.Joint.ReturnGate
