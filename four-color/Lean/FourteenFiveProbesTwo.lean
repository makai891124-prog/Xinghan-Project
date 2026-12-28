import FourteenFiveProbesHits

/-! 把已知中心的读数限制到圆盘时，恰好有两处复用。一处复用会在环上占满全部四个名字。 -/

namespace Xinghan.Joint.FiveProbes

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}

open Probes (character weighted coefficient)
open TriangleMass (tight number)
open Chambers (net)
open AdjacencySum (presents)
variable {B : (V → Bool) → (V → Bool) → Int}

open Chambers (tri)
open Xinghan.Shadow (next atSeat Merge)
open Xinghan.Fixed (Wheel Good pos)
open PairReading (sample together)
variable {o : Seat} {g₁ : V → Color}


theorem unique (w : Wheel G v Y) (k : Good G v g₁)
    (a : hits Y g₁ .p = 1) (b : five (hits Y g₁) = 1) :
    Kempe.Distinct g₁ (Y .p) (Y .q) (Y .s) (Y .t) := by
  have f (i) : 0 ≤ hits Y g₁ i := marked _
  have m := f .q
  have n := f .r
  have u := f .s
  have r := f .t
  unfold five at b
  have z (i) (h : hits Y g₁ i = 0) : g₁ (Y i) ≠ g₁ (Y (next (next i))) := by
    intro e
    simp [hits,mark,e] at h
  exact ⟨k _ _ (w.edge .p),(z .s (by omega)).symm,(k _ _ (w.edge .t)).symm,
    z .q (by omega),(z .t (by omega)).symm,k _ _ (w.edge .s)⟩

theorem two (w : Wheel G v Y) (k : Proper G.edge g₁) : five (hits Y g₁) = 2 := by
  have h : Good G v g₁ := fun x y e => k x y e.1
  have l := at_least w h
  have u := at_most w h
  apply Classical.byContradiction
  intro b
  obtain ⟨o,e⟩ := Fixed.has_merge w h
  have f := w.view o
  have d := unique f h (head_hit e) (by rw [change_view]; omega)
  rcases d.covers (g₁ v) with a|a|a|a
  · exact k _ _ (f.spoke .p) a
  · exact k _ _ (f.spoke .q) a
  · exact k _ _ (f.spoke .s) a
  · exact k _ _ (f.spoke .t) a

theorem recover (w : Wheel G v Y) (k : Good G v g₁) :
    0 ≤ five (hits Y g₁) - 1 ∧ five (hits Y g₁) - 1 ≤ 1 ∧
      (0 < five (hits Y g₁) - 1 → DoubleUse G v) := by
  have l := at_least w k
  have u := at_most w k
  refine ⟨by omega,by omega,fun f => Classical.byContradiction fun b => ?_⟩
  have := one w k b
  omega

end Xinghan.Joint.FiveProbes
