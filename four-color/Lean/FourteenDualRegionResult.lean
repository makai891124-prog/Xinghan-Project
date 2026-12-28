import FourteenDualRegionFlow

/-! 未接回区域的面表若无边界，最小性迫使没有这样的面。这个方向不要求顶点集与每张面相交。 -/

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

theorem missing (m : Completion.scene G s v Y fs)
    (h : ∀ x y, flow ((sheet (cut G v) Y fs P).flatMap sides) x y = 0)
    (j : x ∈ s.erase v) (k : P x) : rooted (cut G v) Y P x := by
  apply Classical.byContradiction
  intro d
  have n := (Disc.prepared m.wheel m.shortest m.sites).parts (hit (free (cut G v) Y P)) h
  have g : free (cut G v) Y P x := ⟨k,d⟩
  obtain ⟨u,w,t|t|t⟩ := (m.sites.2 _).mp j
  · exact n _ t (.inl g)
  · exact n _ t (.inr (.inr g))
  exact n _ t (.inr (.inl g))

theorem all (m : Completion.scene G s v Y fs)
    (h : Support.forest (cut G v) (fun u => ¬P u)) :
    ∀ x ∈ s.erase v, P x → rooted (cut G v) Y P x := by
  have t := circulates m P
  exact fun _ j b => missing m (h.quiet fun u w k => ⟨t.1.2 u w k,t.2 u w k⟩) j b

theorem iff_flow (m : Completion.scene G s v Y fs) (b : meets fs P) :
    DualBands.forest (cut G v) (fun u => ¬P u) ↔
    ∀ x ∈ s.erase v, P x → rooted (cut G v) Y P x := by
  have t := circulates m P
  exact ⟨fun h _ j k => missing m (h _ t.1 t.2) j k,DualBands.entire m b⟩

end Xinghan.Joint.DualRegion
