import FourteenCrossGateResult

/-! 翻动一整个不接触边界与第三点的双色分量，保留具体的翻色函数。 -/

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

noncomputable def turn (G : Graph V) (f : V → Color) (α β : Color) (x : V) :=
  paint f α β (Link G.edge f α β x)

theorem change (n : Supports G l) (m : x ∈ l) (b : sample G l Y Z ρ i p q)
    (a : Two (pair p q) α β x) (d : α ≠ β)
    (h : ¬pinned G (frame Y i) (frame Z i) (pair p q) α β x) :
    let g := turn G (pair p q) α β x
    sample G l Y Z ρ i (fun u => (g u).1) (fun u => (g u).2) ∧ pair p q x ≠ g x := by
  let U := Link G.edge (pair p q) α β x
  let f := paint (pair p q) α β U
  have k : Kempe.Proper G.edge f :=
    swap_proper (DiamondRead.proper b.2.2.1.ok) (component_closed _ _ _ _ _)
  have d₁ (j) : ¬U (frame Y i j) := fun e => h ⟨j,.inl e⟩
  have d₂ (j) : ¬U (frame Z i j) := fun e => h ⟨j,.inr e⟩
  refine ⟨ColorPatch.restore b k (fun _ e => paint_out (fun g => e (ColorPatch.support n m g)))
    (fun j => paint_out (d₁ j)) (fun j => paint_out (d₂ j)),?_⟩
  change pair p q x ≠ f x
  rw [show f x = Kempe.flip α β (pair p q x) from paint_in (show U x from .start a)]
  rcases a with t|t <;> simp [t,Kempe.flip,d,d.symm]

theorem unchanged (u : γ ≠ α) (w : γ ≠ β) :
    f y = γ ↔ turn G f α β x y = γ := by
  by_cases h : Link G.edge f α β x y
  · unfold turn
    rw [paint_in h]
    rcases h.ends with t|t <;> simp [t,Kempe.flip,u.symm,w.symm]
    split <;> first | exact u.symm | exact w.symm
  rw [turn,paint_out h]

theorem ac (G : Graph V) (f : V → Color) (x : V) :
    first f (turn G f cA cC x) :=
  fun _ => ⟨unchanged (by decide) (by decide),unchanged (by decide) (by decide)⟩

theorem ad (G : Graph V) (f : V → Color) (x : V) :
    second f (turn G f cA cD x) :=
  fun _ => ⟨unchanged (by decide) (by decide),unchanged (by decide) (by decide)⟩

theorem distinct (e : pair p q x ≠ pair r t x) : ¬(p = r ∧ q = t) := by
  rintro ⟨rfl,rfl⟩
  exact e rfl

end Xinghan.Joint.GateForest
