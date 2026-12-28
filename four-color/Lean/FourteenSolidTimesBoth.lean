import FourteenTwinAnchorResult

/-! 相邻缺口把一次严格多数加强为每一份实现都取同一色，分组大小任意。 -/

namespace Xinghan.Joint.SolidTimes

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

open TwinAnchor (window)
open HalfWindow (hole)
open PulseField (heavy)
open PhaseMass (mass)

theorem outer_bits (n : 0 < N) (h : window G l Y Z ρ N x y z i) :
    ab (grid G l Y Z ρ) N x i ∧ ab (grid G l Y Z ρ) N x (i+1+1) := by
  have m := h.mid.top
  have u := h.alt i
  have v := h.alt (i+1)
  have k : ¬ab (grid G l Y Z ρ) N x (i+1) := by
    intro b
    unfold ab at b
    unfold cd at m
    omega
  exact ⟨(u.resolve_right (fun g => k g.2)).1,(v.resolve_left (fun g => k g.1)).2⟩

theorem at_left (n : 0 < N) (h : window G l Y Z ρ N x y z i)
    (b : sample G l Y Z ρ (i+1) p q) (k : sample G l Y Z ρ i q r) :
    pair q r z = cC := by
  have t := FourBeat.same h.left k
  have u := FourBeat.same (outer_bits n h).1 k
  have g := DiamondRead.proper k.2.2.1.ok
  have d := g h.face.2.1
  have e := g h.face.2.2
  have f := DiamondRead.together h.face b h.mid
  simp only [pattern,pair,cA,cC,cD,Prod.mk.injEq,ne_eq] at f d e ⊢
  grind only

theorem at_right (n : 0 < N) (h : window G l Y Z ρ N x y z i)
    (b : sample G l Y Z ρ (i+1) p q) (k : sample G l Y Z ρ (i+1+1) r p) :
    pair r p y = cD := by
  have t := FourBeat.same h.right k
  have u := FourBeat.same (outer_bits n h).2 k
  have g := DiamondRead.proper k.2.2.1.ok
  have d := g h.face.1
  have e := g h.face.2.1
  have f := DiamondRead.together h.face b h.mid
  simp only [pattern,pair,cA,cC,cD,Prod.mk.injEq,ne_eq] at f d e ⊢
  grind only

end Xinghan.Joint.SolidTimes
