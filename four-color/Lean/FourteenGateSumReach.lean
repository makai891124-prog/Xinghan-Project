import FourteenGateSumSum

/-! 若每个目的实现至多有一个见证，就能把带重求和化成并集的精确大小。 -/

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

def reached (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (B : (V → Bool) → (V → Bool) → Prop)
    (R : (V → Bool) → (V → Bool) → (V → Bool) → (V → Bool) → Prop)
    (r t : V → Bool) := ∃ p q, sample G l Y Z ρ i p q ∧ B p q ∧ R p q r t

theorem exact_sum (n : l.Nodup)
    (e : ∀ p q r t x y, B p q → B r t → R p q x y → R r t x y → p = r ∧ q = t) :
    total G l Y Z ρ i B (fun p q => tally G l Y Z ρ i (R p q)) =
    tally G l Y Z ρ i (reached G l Y Z ρ i B R) := by
  rw [package]
  unfold total
  unfold tally count
  refine SignedSum.change fun r _ => SignedSum.change fun t _ => ?_
  dsimp only
  by_cases h : reached G l Y Z ρ i B R r t
  · have k := h
    obtain ⟨p,q,b,j,u⟩ := h
    have z := CrossGate.unique (B := fun p q => B p q ∧ R p q r t) n b ⟨j,u⟩
      (fun _ _ _ m => e _ _ _ _ _ _ j m.1 u m.2)
    dsimp only [tally,count] at z
    rw [z]
    simp [k]
  have z : acc (switchCube l) (fun p => acc (switchCube l) fun q =>
      mark (live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q ∧ B p q ∧ R p q r t)) = 0 := by
    refine SignedSum.zero fun p j => SignedSum.zero fun q k => ?_
    have w : ¬(live G (frame Y i) (frame Z i) (TenSlices.signs ρ i) p q ∧ B p q ∧
        R p q r t) := fun y => h ⟨p,q,⟨j,k,y.1⟩,y.2⟩
    simp [mark,w]
  rw [z]
  simp [mark,h]

theorem from_left (n : l.Nodup) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (G : Graph V) (f : V → Color) :
    total G l Y Z ρ i (left f) (fun p q => tally G l Y Z ρ i (right (pair p q))) =
    tally G l Y Z ρ i (reached G l Y Z ρ i (left f) (fun p q => right (pair p q))) := by
  apply exact_sum n
  intro p q r t u v a b c d
  exact CrossGate.inject (CrossGate.sameL a b)
    (fun x => ⟨(c x).1.trans (d x).1.symm,(c x).2.trans (d x).2.symm⟩)

theorem from_right (n : l.Nodup) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (G : Graph V) (f : V → Color) :
    total G l Y Z ρ i (right f) (fun p q => tally G l Y Z ρ i (left (pair p q))) =
    tally G l Y Z ρ i (reached G l Y Z ρ i (right f) (fun p q => left (pair p q))) := by
  apply exact_sum n
  intro p q r t u v a b c d
  exact CrossGate.inject
    (fun x => ⟨(c x).1.trans (d x).1.symm,(c x).2.trans (d x).2.symm⟩)
    (CrossGate.sameR a b)

end Xinghan.Joint.GateSum
