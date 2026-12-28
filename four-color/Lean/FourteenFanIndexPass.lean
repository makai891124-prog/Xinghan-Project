import FourteenFanIndexSum

/-! 单点净量非零时，五个时间切口都要在真实有向面表上出现，方向可同时选定。 -/

namespace Xinghan.Joint.FanIndex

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

open NearSplit (regular skips hits other)
open TenSlices (grid)

open HalfWindow (half hole frequency)

open TightSlots (tightAt)
open PulseField (turnSum)
open Area (add_faces)

open FanWinding (core hit across piece)
variable {L : V → Time}

theorem positive (u : 0 < total E W) : ∃ y z, (y,z) ∈ E ∧ 0 < W y z := by
  induction E with
  | nil => exact False.elim (Int.lt_irrefl 0 u)
  | cons e E ih =>
    obtain ⟨y,z⟩ := e
    rw [total_cons] at u
    by_cases t : 0 < W y z
    · exact ⟨y,z,List.mem_cons_self,t⟩
    obtain ⟨v,w,g,k⟩ := ih (by omega)
    exact ⟨v,w,List.mem_cons_of_mem _ g,k⟩

theorem negative (u : total E W < 0) : ∃ y z, (y,z) ∈ E ∧ W y z < 0 := by
  induction E with
  | nil => exact False.elim (Int.lt_irrefl 0 u)
  | cons e E ih =>
    obtain ⟨y,z⟩ := e
    rw [total_cons] at u
    by_cases t : W y z < 0
    · exact ⟨y,z,List.mem_cons_self,t⟩
    obtain ⟨v,w,g,k⟩ := ih (by omega)
    exact ⟨v,w,List.mem_cons_of_mem _ g,k⟩

def passes (fs : List (Face V)) (A : Time → V → Color → Int) (N : Int) (x : V) (dir : Bool) :=
  ∀ i, ab A N x i → ∃ y z, hole A N x y i ∧ hole A N x z (i+2) ∧
    (if dir then (z,y) ∈ linkTable fs x else (y,z) ∈ linkTable fs x)

theorem complete (a : table G Y N A) (h : Surface G.edge Y fs) (r : core G A N x)
    (o : FanWinding.index fs A N (fun w => w = x) ≠ 0) :
    ∃ dir, passes fs A N x dir := by
  obtain ⟨L,u⟩ := choose a r
  rcases Int.lt_or_gt_of_ne o with t|t
  · refine ⟨false,?_⟩
    intro i g
    have z := time_index a h r u ((NearSplit.again a r.1 i).mp g)
    obtain ⟨y,v,b,k⟩ := negative (z.symm ▸ t : total (linkTable fs x) (flux L (i+2)) < 0)
    have j : L v = i+2 ∧ L v = L y + 2 := by unfold flux mark at k; grind only
    have p := Shore.read_cyclic h (mem_table.mp b)
    have d : L y = i := by
      have e := j.2.symm.trans j.1
      simp only [Fin.ext_iff,Fin.val_add,show ((2 : Time).val) = 2 from rfl] at *
      omega
    exact ⟨y,v,d ▸ u _ p.1,j.1 ▸ u _ (G.symm p.2.2),b⟩
  refine ⟨true,?_⟩
  intro i g
  have z := time_index a h r u ((NearSplit.again a r.1 i).mp g)
  obtain ⟨y,v,b,k⟩ := positive (z.symm ▸ t : 0 < total (linkTable fs x) (flux L (i+2)))
  have j : L y = i+2 ∧ L y = L v + 2 := by unfold flux mark at k; grind only
  have p := Shore.read_cyclic h (mem_table.mp b)
  have d : L v = i := by
    have e := j.2.symm.trans j.1
    simp only [Fin.ext_iff,Fin.val_add,show ((2 : Time).val) = 2 from rfl] at *
    omega
  exact ⟨v,y,d ▸ u _ (G.symm p.2.2),j.1 ▸ u _ p.1,b⟩

end Xinghan.Joint.FanIndex
