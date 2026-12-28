import FourteenAllPinsGlobal

/-! 两个零区在每一层都接回外圈。这里没有对出现三角面的类型作假设。 -/

namespace Xinghan.Joint.AllPins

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

theorem axes (n : Supports G l) (a : fringe G Y Z) (m : alternating (grid G l Y Z ρ) 2 x)
    (b : sample G l Y Z ρ i p q) (j : u ∈ l) :
    (Two (pair p q) cA cC u → rim G (frame Y i) (pair p q) cA cC u) ∧
    (Two (pair p q) cA cD u → rim G (frame Y i) (pair p q) cA cD u) := by
  have z := TenSlices.fringeAt a i
  have d := DiamondRead.bounds
  exact ⟨fun t => ColorPatch.avoid z b.2.2.1 d.1 (all_axis n m b j d.1 (.inl rfl) t)
      (fun k => (ColorPatch.ports k).1),
    fun t => ColorPatch.avoid z b.2.2.1 d.2.1 (all_axis n m b j d.2.1 (.inr rfl) t)
      (fun k => (ColorPatch.ports k).2.1)⟩

theorem zero (n : Supports G l) (a : fringe G Y Z) (m : alternating (grid G l Y Z ρ) 2 x)
    (b : sample G l Y Z ρ i p q) (j : u ∈ l) :
    (p u = false → ∃ k, TwinField.patch G p false u (frame Y i k)) ∧
    (q u = false → ∃ k, TwinField.patch G q false u (frame Y i k)) := by
  have g := axes n a m b j
  have d : Two (pair p q) cA cC = (fun v => p v = false) := by
    funext v
    cases f : q v <;> simp [Two,pair,cA,cC,f]
  have e : Two (pair p q) cA cD = (fun v => q v = false) := by
    funext v
    cases f : p v <;> simp [Two,pair,cA,cD,f]
  unfold rim Link at g
  rw [d,e] at g
  exact g

end Xinghan.Joint.AllPins
