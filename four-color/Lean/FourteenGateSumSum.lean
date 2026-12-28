import FourteenGateContactResult

/-! 对整批实现按下一层的类别大小加权。交换两次求和的顺序，保留每个见证的身份。 -/

namespace Xinghan.Joint.GateSum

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

open GateExact (detail)
open GateForest (turn)
open LastPort (loose)
variable {D E W : List V} {φ : V → (V → Bool) → (V → Bool) → Prop}

open FreeAxes (independent covers basis flag)
open FieldWidth (left_exact right_exact left_min right_min)
variable {m j₁ k₁ : Nat}

open Xinghan.Kempe (Adj)
variable {P Q : V → Prop} {f₀ f₁ f₂ : V → Color}

open SeparatedFields (apart zone region family exchange covers_root)

variable {J K : (V → Bool) → (V → Bool) → Int}
  {R : (V → Bool) → (V → Bool) → (V → Bool) → (V → Bool) → Prop}

noncomputable def total (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (B : (V → Bool) → (V → Bool) → Prop) (J : (V → Bool) → (V → Bool) → Int) :=
  acc (switchCube l) fun p => acc (switchCube l) fun q =>
    mark (live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q ∧ B p q) * J p q

theorem mono (e : ∀ p q, sample G l Y Z ρ i p q → B p q → J p q ≤ K p q) :
    total G l Y Z ρ i B J ≤ total G l Y Z ρ i B K := by
  unfold total
  refine PhaseMass.mono fun p u => PhaseMass.mono fun q v => ?_
  by_cases k : live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q ∧ B p q
  · simpa [mark,k] using e p q ⟨u,v,k.1⟩ k.2
  simp [mark,k]

theorem times (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (B : (V → Bool) → (V → Bool) → Prop) (M : Int) :
    total G l Y Z ρ i B (fun _ _ => M) = M * tally G l Y Z ρ i B := by
  unfold total tally count
  rw [← SignedSum.factor]
  refine SignedSum.change fun p _ => ?_
  rw [← SignedSum.factor]
  exact SignedSum.change fun _ _ => Int.mul_comm _ _

theorem swap {X : Type} (L : List X) (u : X → X → X → X → Int) :
    acc L (fun p => acc L fun q => acc L fun r => acc L fun t => u p q r t) =
    acc L (fun r => acc L fun t => acc L fun p => acc L fun q => u p q r t) := by
  have e (p) :
      acc L (fun q => acc L fun r => acc L fun t => u p q r t) =
      acc L (fun r => acc L fun t => acc L fun q => u p q r t) := by
    rw [SignedSum.exchange]
    exact SignedSum.change fun _ _ => SignedSum.exchange _ _ _
  rw [SignedSum.change (fun p _ => e p),SignedSum.exchange]
  exact SignedSum.change fun _ _ => SignedSum.exchange _ _ _

theorem package (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (B : (V → Bool) → (V → Bool) → Prop)
    (R : (V → Bool) → (V → Bool) → (V → Bool) → (V → Bool) → Prop) :
    total G l Y Z ρ i B (fun p q => tally G l Y Z ρ i (R p q)) =
    total G l Y Z ρ i (fun _ _ => True)
      (fun r t => tally G l Y Z ρ i fun p q => B p q ∧ R p q r t) := by
  unfold total tally count
  simp only [← SignedSum.factor]
  rw [swap]
  refine SignedSum.change fun r _ => SignedSum.change fun t _ =>
    SignedSum.change fun p _ => SignedSum.change fun q _ => ?_
  by_cases a : live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q
  · by_cases e : B p q <;> by_cases k : R p q r t <;> simp [mark,a,e,k]
  simp [mark,a]

end Xinghan.Joint.GateSum
