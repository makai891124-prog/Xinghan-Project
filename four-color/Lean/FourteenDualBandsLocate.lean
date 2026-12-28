import FourteenDualBandsField

/-! 有净流的每条边都必须邻接一个无法接回外圈的互补分量。 -/

namespace Xinghan.Joint.DualBands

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

theorem witness (m : Completion.scene G s v Y fs) (b : meets fs P)
    (c : circulationOn (cut G v) D) (h : supported D (fun u => ¬P u))
    (t : flow D x y ≠ 0) :
    ∃ z, (CyclicFace fs x y z ∨ CyclicFace fs y x z) ∧
      P z ∧ z ∈ s.erase v ∧ ¬rooted (cut G v) Y P z := by
  obtain ⟨T,k⟩ := resolve m c
  obtain ⟨z,u,g⟩ := k.corner t
  have a : tri (cut G v) x y z :=
    g.elim (fun t => Shore.read_cyclic m.shortest.1 t)
      (fun t => Chambers.tri.swap (Shore.read_cyclic m.shortest.1 t))
  have e : P x ∨ P y ∨ P z := by
    rcases g with t|t
    · exact b _ _ _ t
    have o := b _ _ _ t
    grind only
  have l := h x y t
  have j : P z := by grind only
  have n := cut_support (v := v) m.supp
  exact ⟨z,g,j,(n.2 _ _ a.2.1).2,fun p => u (grounded m k h p)⟩

theorem entire (m : Completion.scene G s v Y fs) (b : meets fs P)
    (a : ∀ z ∈ s.erase v, P z → rooted (cut G v) Y P z) :
    forest (cut G v) (fun z => ¬P z) := by
  intro D c h x y
  apply Classical.byContradiction
  intro t
  obtain ⟨z,_,p,j,d⟩ := witness m b c h t
  exact d (a z j p)

theorem contains (m : Completion.scene G s v Y fs) (b : meets fs P)
    (c : circulationOn (cut G v) D) (h : supported D (fun u => ¬P u))
    (a : ∀ z ∈ s.erase v, P z → rooted (cut G v) Y P z ∨ Q z)
    (t : flow D x y ≠ 0) : ∃ z, tri (cut G v) x y z ∧ P z ∧ Q z := by
  obtain ⟨z,g,p,j,d⟩ := witness m b c h t
  exact ⟨z,g.elim (fun t => Shore.read_cyclic m.shortest.1 t)
      (fun t => Chambers.tri.swap (Shore.read_cyclic m.shortest.1 t)),p,(a _ j p).resolve_left d⟩

end Xinghan.Joint.DualBands
