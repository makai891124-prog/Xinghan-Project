import FourteenGateForestTurn

/-! 一处自由 AC 或 AD 分量足以令对应的交界读数至少出现两次。 -/

namespace Xinghan.Joint.GateForest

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

open PulseMass (live count)
open SignedSum (mark acc)
variable {B C : (V → Bool) → (V → Bool) → Prop}

open Xinghan.Shadow (Ink)
open Xinghan.Ten (outer integer_lift)
open Xinghan.Flux (Surface)
open EqualEvents (decode)
open PhaseMass (mass move)
open RimPhase (track)
open SharedTruth (date)
variable {F H : Time → V → Color}

open ReturnGate (atLayer)
open Xinghan.Fixed (cube_nodup)
variable {k : Nat}

open ReturnMass (tally go tone)
open ReturnGate (first second)

open CrossGate (left right star)

theorem manyL (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (m : x ∈ l) (t : Two (pair p q) cA cC x) (h : ¬rim G (frame Y i) (pair p q) cA cC x) :
    2 ≤ tally G l Y Z ρ i (left (pair p q)) := by
  have k : ¬pinned G (frame Y i) (frame Z i) (pair p q) cA cC x :=
    fun e => h (ColorPatch.avoid (TenSlices.fringeAt a i) b.2.2.1 (by decide) e
      (fun j => (ColorPatch.ports j).1))
  obtain ⟨c,z⟩ := change n m b t (by decide) k
  exact CrossGate.twice b c (CrossGate.reflL _) (ac _ _ _) (distinct z)

theorem manyR (n : Supports G l) (a : fringe G Y Z) (b : sample G l Y Z ρ i p q)
    (m : x ∈ l) (t : Two (pair p q) cA cD x) (h : ¬rim G (frame Y i) (pair p q) cA cD x) :
    2 ≤ tally G l Y Z ρ i (right (pair p q)) := by
  have k : ¬pinned G (frame Y i) (frame Z i) (pair p q) cA cD x :=
    fun e => h (ColorPatch.avoid (TenSlices.fringeAt a i) b.2.2.1 (by decide) e
      (fun j => (ColorPatch.ports j).2.1))
  obtain ⟨c,z⟩ := change n m b t (by decide) k
  exact CrossGate.twice b c (CrossGate.reflR _) (ad _ _ _) (distinct z)

theorem complement (p q : V → Bool) :
    ((fun x => ¬Two (pair p q) cB cD x) = Two (pair p q) cA cC) ∧
    ((fun x => ¬Two (pair p q) cB cC x) = Two (pair p q) cA cD) := by
  constructor <;> funext u <;> cases h : p u <;> cases t : q u <;>
    simp [Two,pair,cA,cB,cC,cD,h,t]

theorem trees (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (b : sample (cut G v) (s.erase v) Y Z ρ i p q) :
    (tally (cut G v) (s.erase v) Y Z ρ i (left (pair p q)) < 2 →
      Support.forest (cut G v) (Two (pair p q) cB cD)) ∧
    (tally (cut G v) (s.erase v) Y Z ρ i (right (pair p q)) < 2 →
      Support.forest (cut G v) (Two (pair p q) cB cC)) := by
  have k := DiamondRead.proper b.2.2.1.ok
  have n := cut_support (v := v) m.supp
  obtain ⟨j,t⟩ := complement p q
  rw [CycleForest.complementary m k,CycleForest.complementary m k]
  constructor
  · intro g u d r
    rw [j]
    apply CycleForest.moved Y _ i
    exact Classical.byContradiction (fun e => Int.not_le.mpr g
      (manyL n a b d ((congrFun j u).mp r) e))
  intro g u d r
  rw [t]
  apply CycleForest.moved Y _ i
  exact Classical.byContradiction (fun e => Int.not_le.mpr g
    (manyR n a b d ((congrFun t u).mp r) e))

end Xinghan.Joint.GateForest
