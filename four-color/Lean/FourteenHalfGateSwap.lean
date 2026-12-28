import FourteenGateTravelResult

/-! 两条合法轨迹只要在某一层共享入端读数，就能在那里交换全部后续帧。 -/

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

def splice (T U : Film V) (k n : Nat) := if n < k then T n else U n

theorem join (a : run G Y i T) (b : run G Y i U)
    (e : first (T k) (U k)) : run G Y i (splice T U k) := by
  constructor
  · intro n
    unfold splice
    split
    · exact a.valid n
    exact b.valid n
  · intro n j
    unfold splice
    split
    · exact a.outerAt n j
    exact b.outerAt n j
  intro n
  by_cases z : n+1 < k
  · rw [splice,ite_eq_left (by omega : n < k),splice,ite_eq_left z]
    exact a.pass n
  by_cases u : n < k
  · have v : k = n+1 := by omega
    subst k
    rw [splice,ite_eq_left u,splice,ite_eq_right z]
    intro x
    exact ⟨(a.pass n x).1.trans (e x).2,(a.pass n x).2.trans (e x).1⟩
  rw [splice,ite_eq_right u,splice,ite_eq_right z]
  exact b.pass n

theorem blocked (s : Surface G.edge Y fs) (a : run G Y i T) (b : run G Y i U)
    (t : k ≤ 10) (e : first (T k) (U k)) : ¬first (T 0) (U 10) := by
  intro u
  have h := ReturnGate.no_first s (join a b e)
  have h₁ : splice T U k 10 = U 10 := ite_eq_right (by omega)
  rw [h₁] at h
  by_cases r : 0 < k
  · rw [splice,ite_eq_left r] at h
    exact h u
  have z : k = 0 := by omega
  subst k
  exact h (fun x => ⟨(e x).1.symm.trans (u x).1,(e x).2.symm.trans (u x).2⟩)

end Xinghan.Joint.HalfGate
