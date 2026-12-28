import FourteenJointFanResult

/-! 按任一可观察条件拆分同一个计数。份数为一的一格唯一确定两份完整报告。 -/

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

theorem separate (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (B C : (V → Bool) → (V → Bool) → Prop) :
    count G l Y Z ρ (fun p q => B p q ∧ C p q) +
    count G l Y Z ρ (fun p q => B p q ∧ ¬C p q) = count G l Y Z ρ B := by
  unfold count
  rw [PulseMass.plus]
  apply SignedSum.change
  intro p _
  rw [PulseMass.plus]
  apply SignedSum.change
  intro q _
  by_cases h : C p q <;> simp [mark,h]

theorem lower (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (u : B p q) (v : B r t) (e : C p q) (d : ¬C r t) :
    2 ≤ count G l (frame Y i) (frame Z i) (TenSlices.signs ρ i) B := by
  rw [← separate _ _ _ _ _ B C]
  have s : 0 < count G l (frame Y i) (frame Z i) (TenSlices.signs ρ i)
      (fun p q => B p q ∧ C p q) :=
    (PulseMass.occurs _ _ _ _ _ _).mpr ⟨_,b.1,_,b.2.1,b.2.2,u,e⟩
  have w : 0 < count G l (frame Y i) (frame Z i) (TenSlices.signs ρ i)
      (fun p q => B p q ∧ ¬C p q) :=
    (PulseMass.occurs _ _ _ _ _ _).mpr ⟨_,c.1,_,c.2.1,c.2.2,v,d⟩
  omega

theorem unique (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (h : grid G l Y Z ρ i x (pair p q x) = 1) (k : pair p q x = pair r t x) :
    p = r ∧ q = t := by
  apply Classical.byContradiction
  intro z
  have f := lower (B := fun u w => pair u w x = pair p q x)
    (C := fun u w => p = u ∧ q = w) b c rfl k.symm ⟨rfl,rfl⟩ z
  change 2 ≤ grid G l Y Z ρ i x (pair p q x) at f
  omega

theorem one (m : alternating (grid G l Y Z ρ) 2 x) (b : sample G l Y Z ρ i p q) :
    grid G l Y Z ρ i x (pair p q x) = 1 := by
  have k := FourBeat.supported b x
  change 0 < grid G l Y Z ρ i x (pair p q x) at k
  have h : ab (grid G l Y Z ρ) 2 x i ∨ cd (grid G l Y Z ρ) 2 x i :=
    (m i).imp And.left And.left
  unfold ab cd at h
  rcases PulseField.colors (pair p q x) with e|e|e|e <;> rw [e] at k ⊢ <;> omega

theorem by_center (m : alternating (grid G l Y Z ρ) 2 x)
    (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t) (e : p x = r x) :
    p = r ∧ q = t :=
  unique b c (one m b) (Prod.ext e ((FourBeat.locked m b c).mp e))

end Xinghan.Joint.TinyFiber
