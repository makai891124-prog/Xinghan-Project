import FourteenBinaryWidthLower

/-! 若所读坐标已足以识别整份实现，就不可能超过这个幂次。 -/

namespace Xinghan.Joint.BinaryWidth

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

theorem forget (h : faithful G l Y Z ρ i B φ (x::W))
    (e : ∀ p q r t, C p q → C r t → (φ x p q ↔ φ x r t)) :
    faithful G l Y Z ρ i (fun p q => B p q ∧ C p q) φ W := by
  rintro p q r t b c ⟨u,k⟩ ⟨v,j⟩ y
  apply h p q r t b c u v
  intro z a
  rcases List.mem_cons.mp a with rfl|a
  · exact e _ _ _ _ k j
  exact y z a

theorem limit (n : l.Nodup) (h : faithful G l Y Z ρ i B φ W) :
    tally G l Y Z ρ i B ≤ (2:Int)^W.length := by
  induction W generalizing B with
  | nil =>
    rw [List.length_nil,Int.pow_zero]
    by_cases k : 0 < tally G l Y Z ρ i B
    · obtain ⟨p,m,q,u,y,z⟩ := (PulseMass.occurs _ _ _ _ _ _).mp k
      have b : sample G l Y Z ρ i p q := ⟨m,u,y⟩
      exact Int.le_of_eq (CrossGate.unique n b z (fun r t c v =>
        h p q r t b c z v (fun x a => by cases a)))
    omega
  | cons x W ih =>
    have u := ih (forget (C := φ x) h (fun _ _ _ _ a b => ⟨fun _ => b,fun _ => a⟩))
    have v := ih (forget (C := fun p q => ¬φ x p q) h
      (fun _ _ _ _ a b => ⟨fun s => False.elim (a s),fun s => False.elim (b s)⟩))
    have k : tally G l Y Z ρ i (fun p q => B p q ∧ φ x p q) +
        tally G l Y Z ρ i (fun p q => B p q ∧ ¬φ x p q) = tally G l Y Z ρ i B :=
      TinyFiber.separate _ _ _ _ _ B (φ x)
    rw [List.length_cons,Int.pow_succ]
    omega

theorem exact_width (n : l.Nodup) (d : W.Nodup)
    (h : changes G l Y Z ρ i B φ W) (k : faithful G l Y Z ρ i B φ W)
    (b : sample G l Y Z ρ i p q) (u : B p q) :
    tally G l Y Z ρ i B = (2:Int)^W.length :=
  Int.le_antisymm (limit n k) (bound d h b u)

end Xinghan.Joint.BinaryWidth
