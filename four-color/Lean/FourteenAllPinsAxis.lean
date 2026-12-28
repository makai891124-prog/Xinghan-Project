import FourteenForcedChangeResult

/-! 固定一位的双色交换无法改变交替点。若在某处仍能作组内交换，就有至少四份实现。 -/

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

def axis (α β : Color) := α.1 = β.1 ∨ α.2 = β.2

theorem intact (d : axis α β) (f : V → Color) (P : V → Prop) (x : V) :
    (f x).1 = (paint f α β P x).1 ∨ (f x).2 = (paint f α β P x).2 := by
  by_cases u : P x
  · rw [paint_in u]
    unfold Kempe.flip
    unfold axis at d
    split <;> grind only
  exact .inl (congrArg Prod.fst (paint_out u).symm)

theorem check_axis (n : Supports G l) (m : alternating (grid G l Y Z ρ) N x)
    (b : sample G l Y Z ρ i p q) (j : u ∈ l) (e : α ≠ β) (a : axis α β)
    (t : Two (pair p q) α β u) (k : ¬pinned G (frame Y i) (frame Z i) (pair p q) α β u) :
    4 ≤ N := by
  let P := Link G.edge (pair p q) α β u
  let f := paint (pair p q) α β P
  have g : Kempe.Proper G.edge f :=
    swap_proper (DiamondRead.proper b.2.2.1.ok) (component_closed _ _ _ _ _)
  have d₁ (j) : ¬P (frame Y i j) := fun z => k ⟨j,.inl z⟩
  have d₂ (j) : ¬P (frame Z i j) := fun z => k ⟨j,.inr z⟩
  have c := ColorPatch.restore b g (fun _ e => paint_out (fun h => e (ColorPatch.support n j h)))
    (fun j => paint_out (d₁ j)) (fun j => paint_out (d₂ j))
  have v : p x = (f x).1 :=
    (intact a (pair p q) P x).elim id ((FourBeat.locked m b c).mpr)
  apply TinyFiber.four m b c v
  rintro ⟨l,r⟩
  have h : pair p q u = f u := Prod.ext (congrFun l u) (congrFun r u)
  have o : P u := .start t
  rw [show f u = Kempe.flip α β (pair p q u) from paint_in o] at h
  rcases t with d|d <;> simp [d,Kempe.flip,e,e.symm] at h

theorem all_axis (n : Supports G l) (m : alternating (grid G l Y Z ρ) 2 x)
    (b : sample G l Y Z ρ i p q) (j : u ∈ l) (e : α ≠ β) (a : axis α β)
    (t : Two (pair p q) α β u) : pinned G (frame Y i) (frame Z i) (pair p q) α β u := by
  apply Classical.byContradiction
  intro k
  have h := check_axis n m b j e a t k
  omega

end Xinghan.Joint.AllPins
