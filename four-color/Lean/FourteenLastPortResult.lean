import FourteenLastPortOnly

/-! 若唯一可用的第三点还与另一个第三点相邻，互补色对也必须是森林。 -/

namespace Xinghan.Joint.LastPort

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

open AllPins (axis)
open DualBands (rooted)
variable {j₀ : Seat}

def contact (G : Graph V) (Z : Seat → V) (j : Seat) :=
  ∃ k, G.edge (Z j) (Z k)

theorem shut (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : alternating (grid (cut G v) l Y Z ρ) 2 x)
    (b : sample (cut G v) l Y Z ρ i p q) (e : α ≠ β) (f : axis α β)
    (k : single α β j₀) (c : contact (cut G v) (frame Z i) j₀)
    (j : u ∈ l) (t : Two (pair p q) α β u) :
    rim (cut G v) (frame Y i) (pair p q) α β u := by
  have h := ColorPatch.upgrade (TenSlices.view w i) d (TenSlices.fringeAt a i) b.2.2.1 e
    (AllPins.all_axis n m b j e f t)
  apply ColorPatch.direct h
  intro o r
  have z := k o r
  subst o
  obtain ⟨seat,g⟩ := c
  refine ⟨seat,g,fun v' => ?_⟩
  have u := k seat v'
  subst seat
  exact (cut G v).irr _ g

theorem opposite (p q : V → Bool) :
    ((fun x => ¬Two (pair p q) cA cC x) = Two (pair p q) cB cD) ∧
    ((fun x => ¬Two (pair p q) cA cD x) = Two (pair p q) cB cC) := by
  constructor <;> funext u <;> cases h : p u <;> cases t : q u <;>
    simp [Two,pair,cA,cB,cC,cD,h,t]

theorem forests (w : Completion.scene G s v Y fs) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z)
    (m : alternating (grid (cut G v) (s.erase v) Y Z ρ) 2 x)
    (b : sample (cut G v) (s.erase v) Y Z ρ i p q) :
    (contact (cut G v) (frame Z i) .r → Support.forest (cut G v) (Two (pair p q) cA cC)) ∧
    (contact (cut G v) (frame Z i) .t → Support.forest (cut G v) (Two (pair p q) cA cD)) := by
  have k := DiamondRead.proper b.2.2.1.ok
  have n := cut_support (v := v) w.supp
  rw [CycleForest.complementary w k,CycleForest.complementary w k]
  constructor
  · intro h u j t
    rw [(opposite p q).1]
    exact CycleForest.moved Y _ i
      (shut n w.wheel d a m b (by decide : cB ≠ cD) (.inl rfl) bd h j
        ((congrFun (opposite p q).1 u).mp t))
  intro h u j t
  rw [(opposite p q).2]
  exact CycleForest.moved Y _ i
    (shut n w.wheel d a m b (by decide : cB ≠ cC) (.inr rfl) bc h j
      ((congrFun (opposite p q).2 u).mp t))

end Xinghan.Joint.LastPort
