import FourteenDualRegionResult

/-! 把整数闭流判据与删去一条边后没有绕路的森林定义接通。 -/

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

theorem path (k : Walk (skip G a b).edge P x y) :
    ∃ D, Travel G.edge y x D ∧ ∀ u w, (u,w) ∈ D →
      P u ∧ P w ∧ ¬ (u = a ∧ w = b) ∧ ¬ (u = b ∧ w = a) := by
  induction k with
  | start => exact ⟨[],.here _,by simp⟩
  | @step u w t e j ih =>
    have n : (skip G a b).edge w u := e.elim (skip G a b).symm id
    obtain ⟨D,h,m⟩ := ih
    refine ⟨(w,u)::D,.next n.1 h,?_⟩
    intro i k g
    rcases List.mem_cons.mp g with r|r
    · cases r
      exact ⟨j,t.ends,n.2⟩
    exact m i k r

theorem no_detour (m : forest G P) : Support.forest G P := by
  intro x y e b c k
  obtain ⟨D,t,g⟩ := path k
  have h : supported ((x,y)::D) P := by
    have r (u w) (f : (u,w) ∈ (x,y)::D) : P u ∧ P w := by
      rcases List.mem_cons.mp f with p|p
      · cases p; exact ⟨b,c⟩
      exact ⟨(g u w p).1,(g u w p).2.1⟩
    intro u w z
    exact (net_mem z).elim (r _ _) (fun a => (r _ _ a).symm)
  have u := m _ (Eliminate.closed_walk (.next e t)) h x y
  have q : flow D x y = 0 := by
    apply Classical.byContradiction
    intro n
    rcases net_mem n with j|j
    · exact (g x y j).2.2.1 ⟨rfl,rfl⟩
    exact (g y x j).2.2.2 ⟨rfl,rfl⟩
  have r : y ≠ x := fun a => G.irr _ (a ▸ e)
  unfold flow at u q
  rw [total_cons,q] at u
  simp [unitEdge,unitOf,r] at u

theorem iff_root (m : Completion.scene G s v Y fs) (b : meets fs P) :
    Support.forest (cut G v) (fun u => ¬P u) ↔
    ∀ x ∈ s.erase v, P x → rooted (cut G v) Y P x :=
  ⟨DualRegion.all m,fun t => no_detour (DualBands.entire m b t)⟩

end Xinghan.Joint.CycleForest
