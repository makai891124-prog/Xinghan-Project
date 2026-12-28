import FourteenSolidTimesResult

/-! 任取奇数次出现的三层邻域及一个 AB 层。按先前的有向经过定理选面，允许原面方向与时间方向相反。 -/

namespace Xinghan.Joint.JointFan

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

open TwinAnchor (window meeting)
open HalfWindow (hole)
open PhaseMass (mass)
open FanWinding (core)
open Xinghan.Joint.Stream (linkTable mem_table)
open Xinghan.Flux (Surface)

theorem real_triangle (b : Surface G.edge Y fs) {dir : Bool}
    (u : if dir then (z,y) ∈ linkTable fs x else (y,z) ∈ linkTable fs x) : tri G x y z := by
  cases dir
  · exact Shore.read_cyclic b (mem_table.mp u)
  have h : tri G x z y := Shore.read_cyclic b (mem_table.mp u)
  exact ⟨G.symm h.2.2,G.symm h.2.1,G.symm h.1⟩

theorem select (a : table G Y N (grid G l Y Z ρ)) (b : Surface G.edge Y fs)
    (e : core G (grid G l Y Z ρ) N x) (o : (linkTable fs x).length % 2 = 1) :
    ∃ dir : Bool, ∀ i, ab (grid G l Y Z ρ) N x i →
      ∃ y z, (if dir then (z,y) ∈ linkTable fs x else (y,z) ∈ linkTable fs x) ∧
        window G l Y Z ρ N x y z i := by
  obtain ⟨dir,u⟩ := (FanIndex.unit a b e o).2
  refine ⟨dir,fun i k => ?_⟩
  obtain ⟨y,z,h,j,t⟩ := u i k
  have f := real_triangle b t
  exact ⟨y,z,t,TwinAnchor.build a e.1 f (e.2 y f.1).2.1 (e.2 z (G.symm f.2.2)).2.1 h j⟩

theorem each (a : table G Y N (grid G l Y Z ρ)) (b : Surface G.edge Y fs)
    (e : core G (grid G l Y Z ρ) N x) (o : (linkTable fs x).length % 2 = 1)
    (t : cd (grid G l Y Z ρ) N x j) :
    ∃ y z i, j = i+1 ∧ window G l Y Z ρ N x y z i := by
  obtain ⟨i,rfl⟩ := SoloClock.prev j
  obtain ⟨_,u⟩ := select a b e o
  obtain ⟨y,z,_,g⟩ := u i ((NearSplit.shift a e.1 i).1.mpr t)
  exact ⟨y,z,i,rfl,g⟩

end Xinghan.Joint.JointFan
