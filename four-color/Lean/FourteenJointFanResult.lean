import FourteenJointFanSelect

/-! 从有向面表直接提取每个 CD 层的同根约束。给出一条可证伪的必要条件。 -/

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

def parallel (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (x y z : V) (j : Time) :=
  (∀ p q, sample G l Y Z ρ j p q →
    pattern (pair p q) x y z ∧
    (meeting G p q y z (frame Y j .r) ↔ pair p q x = cC) ∧
    (meeting G p q y z (frame Y j .p) ↔ pair p q x = cD)) ∧
  ∃ p q r t, sample G l Y Z ρ j p q ∧ sample G l Y Z ρ j r t ∧
    meeting G p q y z (frame Y j .r) ∧ meeting G r t y z (frame Y j .p) ∧
    ¬DiamondRead.joined G l Y Z ρ j p q r t

theorem common (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < N) (g : window (cut G v) l Y Z ρ N x y z i) :
    parallel (cut G v) l Y Z ρ x y z (i+1) :=
  ⟨fun _ _ b => ⟨DiamondRead.together g.face b g.mid,TwinAnchor.unique n w d a b g⟩,
    TwinAnchor.both n w d a m g⟩

theorem required (w : Completion.scene G s v Y fs) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < mass (cut G v) (s.erase v) Y Z ρ)
    (e : core (cut G v) (grid (cut G v) (s.erase v) Y Z ρ) (mass (cut G v) (s.erase v) Y Z ρ) x)
    (o : (linkTable fs x).length % 2 = 1) :
    let A := grid (cut G v) (s.erase v) Y Z ρ
    let N := mass (cut G v) (s.erase v) Y Z ρ
    ∃ dir : Bool, ∀ i, ab A N x i → ∃ y z,
      (if dir then (z,y) ∈ linkTable fs x else (y,z) ∈ linkTable fs x) ∧
      parallel (cut G v) (s.erase v) Y Z ρ x y z (i+1) ∧ A (i+2) y cD = N ∧ A i z cC = N := by
  have n := cut_support (v := v) w.supp
  obtain ⟨dir,u⟩ := select (TenSlices.assemble n w.wheel d a m) w.shortest.1 e o
  refine ⟨dir,fun i k => ?_⟩
  obtain ⟨y,z,t,g⟩ := u i k
  exact ⟨y,z,t,common n w.wheel d a m g,SolidTimes.ends n w.wheel d a m g⟩

def connected (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (j : Time) :=
  ∀ p q r t, sample G l Y Z ρ j p q → sample G l Y Z ρ j r t →
    DiamondRead.joined G l Y Z ρ j p q r t

theorem test (a : table G Y N (grid G l Y Z ρ)) (b : Surface G.edge Y fs)
    (e : core G (grid G l Y Z ρ) N x) (o : (linkTable fs x).length % 2 = 1)
    (t : cd (grid G l Y Z ρ) N x j) : ¬connected G l Y Z ρ j := by
  obtain ⟨y,z,i,rfl,u⟩ := each a b e o t
  obtain ⟨p,q,r,t,b,c,k⟩ := DiamondRead.separated u.face a.pos u.mid
  exact fun m => k (m p q r t b c)

end Xinghan.Joint.JointFan
