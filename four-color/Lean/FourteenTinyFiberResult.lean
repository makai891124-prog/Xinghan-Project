import FourteenTinyFiberOne

/-! 标签相同却有两份不同的实现，必将交替点的所在组容量提高到四。 -/

namespace Xinghan.Joint.TinyFiber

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

theorem doubled (m : alternating (grid G l Y Z ρ) N x) (b : sample G l Y Z ρ i p q) :
    2 * grid G l Y Z ρ i x (pair p q x) = N := by
  have k := FourBeat.supported b x
  change 0 < grid G l Y Z ρ i x (pair p q x) at k
  have h : ab (grid G l Y Z ρ) N x i ∨ cd (grid G l Y Z ρ) N x i :=
    (m i).imp And.left And.left
  unfold ab cd at h
  rcases PulseField.colors (pair p q x) with e|e|e|e <;> rw [e] at k ⊢ <;> omega

theorem four (m : alternating (grid G l Y Z ρ) N x)
    (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (e : p x = r x) (z : ¬(p = r ∧ q = t)) : 4 ≤ N := by
  have k : pair p q x = pair r t x := Prod.ext e ((FourBeat.locked m b c).mp e)
  have f := lower (B := fun u w => pair u w x = pair p q x)
    (C := fun u w => p = u ∧ q = w) b c rfl k.symm ⟨rfl,rfl⟩ z
  change 2 ≤ grid G l Y Z ρ i x (pair p q x) at f
  have d := doubled m b
  omega

theorem dichotomy (m : alternating (grid G l Y Z ρ) N x)
    (b : sample G l Y Z ρ i p q) : N = 2 ∨ 4 ≤ N := by
  have k := FourBeat.supported b x
  change 0 < grid G l Y Z ρ i x (pair p q x) at k
  have u := doubled m b
  omega

theorem either (m : alternating (grid G l Y Z ρ) 2 x)
    (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (d : p x ≠ r x) {p' q' : V → Bool} (e : sample G l Y Z ρ i p' q') :
    (p' = p ∧ q' = q) ∨ (p' = r ∧ q' = t) := by
  have k : p' x = p x ∨ p' x = r x := by
    by_cases h : p' x = r x
    · exact .inr h
    exact .inl ((SquareTurn.off (Ne.symm h)).trans (SquareTurn.off d.symm).symm)
  exact k.imp (by_center m e b) (by_center m e c)

end Xinghan.Joint.TinyFiber
