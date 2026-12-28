import FourteenGateExactDetail

/-! 读数只有一份实现，当且仅当读出的那一侧本身是森林。 -/

namespace Xinghan.Joint.GateExact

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

theorem trees_iff (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (b : sample (cut G v) (s.erase v) Y Z ρ i p q) :
    (Support.forest (cut G v) (Two (pair p q) cB cD) ↔
      tally (cut G v) (s.erase v) Y Z ρ i (left (pair p q)) = 1) ∧
    (Support.forest (cut G v) (Two (pair p q) cB cC) ↔
      tally (cut G v) (s.erase v) Y Z ρ i (right (pair p q)) = 1) := by
  have n := cut_support (v := v) m.supp
  have u := GateForest.trees m a b
  have k := DiamondRead.proper b.2.2.1.ok
  obtain ⟨j,t⟩ := GateForest.complement p q
  refine ⟨⟨?_,fun e => u.1 (by omega)⟩,⟨?_,fun e => u.2 (by omega)⟩⟩
  · intro f
    have z := (CycleForest.complementary m k cB cD).mp f
    rw [j] at z
    exact CrossGate.unique n.1 b (CrossGate.reflL _) (fun _ _ c e =>
      use_root b c (detailL e) fun x h o => z x h ((congrFun j x).mpr o))
  intro f
  have z := (CycleForest.complementary m k cB cC).mp f
  rw [t] at z
  exact CrossGate.unique n.1 b (CrossGate.reflR _) (fun _ _ c e =>
    use_root b c (detailR e) fun x h o => z x h ((congrFun t x).mpr o))

theorem size (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (d : ¬DoubleUse G v) (b : sample (cut G v) (s.erase v) Y Z ρ i p q) :
    let N := mass (cut G v) (s.erase v) Y Z ρ
    let D := Support.forest (cut G v) (Two (pair p q) cB cD)
    let C := Support.forest (cut G v) (Two (pair p q) cB cC)
    ((¬D ∨ ¬C) → 4 ≤ N) ∧ (¬D → ¬C → 5 ≤ N) := by
  have n := cut_support (v := v) m.supp
  have k := CrossGate.joint n m.wheel d a m.shortest.1 b
  have r := CrossGate.lower b (B := right (pair p q)) (CrossGate.reflR _)
  have l := CrossGate.lower b (B := left (pair p q)) (CrossGate.reflL _)
  dsimp only at k ⊢
  rw [(trees_iff m a b).1,(trees_iff m a b).2]
  constructor <;> omega

theorem both (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (d : ¬DoubleUse G v) (b : sample (cut G v) (s.erase v) Y Z ρ i p q)
    (h : mass (cut G v) (s.erase v) Y Z ρ < 4) :
    Support.forest (cut G v) (Two (pair p q) cB cD) ∧
    Support.forest (cut G v) (Two (pair p q) cB cC) := by
  have k := (size m a d b).1
  exact ⟨Classical.byContradiction (fun e => Int.not_le.mpr h (k (.inl e))),
    Classical.byContradiction (fun e => Int.not_le.mpr h (k (.inr e)))⟩

theorem either (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z)
    (d : ¬DoubleUse G v) (b : sample (cut G v) (s.erase v) Y Z ρ i p q)
    (h : mass (cut G v) (s.erase v) Y Z ρ < 5) :
    Support.forest (cut G v) (Two (pair p q) cB cD) ∨
    Support.forest (cut G v) (Two (pair p q) cB cC) :=
  Classical.or_iff_not_imp_left.mpr (fun e => Classical.byContradiction
    (fun k => Int.not_le.mpr h ((size m a d b).2 e k)))

end Xinghan.Joint.GateExact
