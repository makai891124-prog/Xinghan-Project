import FourteenGateMarkResult

/-! 同一层中由共用入端或出端组成的任意有限链都不改变标签。 -/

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

def incident (f g : V → Color) := first f g ∨ second f g

theorem swap (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (c : present (cut G v) l Y Z ρ (atLayer i k) g)
    (c' : present (cut G v) l Y Z ρ (atLayer i k) g')
    (z : k < 10) (e : incident g g') :
    label (cut G v) l Y Z ρ i f k g ↔ label (cut G v) l Y Z ρ i f k g' := by
  obtain ⟨p,q,b,rfl⟩ := onto n w d a i k c
  obtain ⟨r,t,b',rfl⟩ := onto n w d a i k c'
  rw [read n w d a s h b (Nat.le_of_lt z) (CrossGate.reflL _),
    read n w d a s h b' (Nat.le_of_lt z) (CrossGate.reflL _)]
  exact HalfGate.either n w d a s h b b' z e

theorem chain (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (z : k < 10) (e : Walk incident (present (cut G v) l Y Z ρ (atLayer i k)) g g') :
    label (cut G v) l Y Z ρ i f k g ↔ label (cut G v) l Y Z ρ i f k g' := by
  induction e with
  | start => exact Iff.rfl
  | step j q u ih =>
    rcases q with q|q
    · exact ih.trans (swap n w d a s h j.ends u z q)
    exact ih.trans (swap n w d a s h u j.ends z q).symm

theorem split (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : 2 * tally (cut G v) l Y Z ρ i (left f) = mass (cut G v) l Y Z ρ)
    (j : sample (cut G v) l Y Z ρ i p q)
    (z : k < 10) : ∃ g g', present (cut G v) l Y Z ρ (atLayer i k) g ∧
      present (cut G v) l Y Z ρ (atLayer i k) g' ∧
      ¬Walk incident (present (cut G v) l Y Z ρ (atLayer i k)) g g' := by
  have e := ReturnMass.valid n w d a j 10
  rw [ReturnGate.ten] at e
  refine ⟨_,_,⟨_,_,ReturnMass.valid n w d a j k,rfl⟩,
    ⟨_,_,ReturnMass.valid n w d a e k,rfl⟩,?_⟩
  intro u
  have m := chain n w d a s h z u
  have y := (read n w d a s h j (Nat.le_of_lt z) (CrossGate.reflL _)).symm.trans
    (m.trans (read n w d a s h e (Nat.le_of_lt z) (CrossGate.reflL _)))
  have v := (HalfGate.toggle n w d a s h j).symm.trans y
  exact (fun y => y (v.mp y)) (fun e => v.mpr e e)

end Xinghan.Joint.GateMark
