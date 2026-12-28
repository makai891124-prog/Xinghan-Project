import FourteenDualRegionFace

/-! 只取未接回分量的面表。它的边界给出一个支撑在补集上的整数闭流。 -/

namespace Xinghan.Joint.DualRegion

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

open DualBands (supported rooted meets)
open Core (uses prune)
open Support (take belongs)
variable {t₀ : Face V}

noncomputable def sheet (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (P : V → Prop) :=
  take fs (hit (free G Y P))

theorem boundary (m : Completion.scene G s v Y fs) (n : ∀ i, x ≠ Y i) (y : V) :
    flow (fs.flatMap sides) x y = 0 := by
  unfold flow
  rw [Surgery.side_sum m.shortest.1 (Xinghan.Joint.Stream.unit_skew _ _)]
  have u (i) : Y i ≠ x := (n i).symm
  simp [border,total,Xinghan.Joint.Stream.unitEdge,u]

theorem silent (m : Completion.scene G s v Y fs) (b : P x) (y : V) :
    flow ((sheet (cut G v) Y fs P).flatMap sides) x y = 0 := by
  by_cases z : rooted (cut G v) Y P x
  · apply Core.vacuous
    intro t j
    have k := belongs.mp j
    exact no_side m z k.1 k.2
  have u : free (cut G v) Y P x := ⟨b,z⟩
  have a : ∀ i, x ≠ Y i := by
    intro i e
    subst x
    exact z ⟨i,.start b⟩
  have f : flow ((prune fs (hit (free (cut G v) Y P))).flatMap sides) x y = 0 :=
    Core.vacuous fun _ j e => (Core.in_prune.mp j).2 (incident u e)
  have e := Support.combined fs (hit (free (cut G v) Y P)) x y
  unfold sheet
  rw [boundary m a,f] at e
  omega

theorem circulates (m : Completion.scene G s v Y fs) (P : V → Prop) :
    let D := (sheet (cut G v) Y fs P).flatMap sides
    circulationOn (cut G v) D ∧ supported D (fun z => ¬P z) := by
  have k : Eliminate.validFaces (cut G v) (sheet (cut G v) Y fs P) :=
    fun t e => m.shortest.1.1 t (belongs.mp e).1
  refine ⟨⟨Support.circulation _,fun _ _ => k.supports_flow⟩,?_⟩
  intro x y n
  refine ⟨fun t => n (silent m t y),fun t => n ?_⟩
  rw [flow_skew,silent m t]
  rfl

end Xinghan.Joint.DualRegion
