import FourteenCycleForestTwo

/-! 在一份实现中看见 BC 或 BD 的绕路，就可将有交替点的那一整组的重量提高到四。 -/

namespace Xinghan.Joint.CycleForest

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

open Xinghan.Ten (Edge sides border)
open Xinghan.Joint.Stream (flow out total flow_skew)
open Eliminate (circulationOn)
open FaceWeight (weights quiet)
open TwinField (patch)
variable {D E : List (Edge V)} {T U : V → V → Int} {P Q : V → Prop}

open DualBands (forest supported meets rooted)
open Crossing (skip)
open Xinghan.Joint.Stream (net_mem unitEdge total_cons out_single)

theorem four (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (h : alternating (grid (cut G v) (s.erase v) Y Z ρ) N x)
    (b : sample (cut G v) (s.erase v) Y Z ρ i p q)
    (c : ¬Support.forest (cut G v) (Two (pair p q) cB cD) ∨
         ¬Support.forest (cut G v) (Two (pair p q) cB cC)) : 4 ≤ N := by
  rcases TinyFiber.dichotomy h b with e|e
  · subst N
    exact c.elim (fun t => False.elim (t (fixed m a h b).1))
      (fun t => False.elim (t (fixed m a h b).2))
  exact e

theorem join (h : Walk G.edge P u x) (k : Walk G.edge P x y) : Walk G.edge P u y := by
  induction k with
  | start => exact h
  | step _ e b ih => exact ih.step e b

theorem close (h : Walk G.edge P u x) (k : Walk G.edge P y x) : Walk G.edge P u y :=
  join h (reverse_walk k)

end Xinghan.Joint.CycleForest
