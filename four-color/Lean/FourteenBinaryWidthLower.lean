import FourteenGateMarkChain

/-! 若能逐个翻动独立坐标，就至少有相应幂次那么多实现。 -/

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

def changes (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (B : (V → Bool) → (V → Bool) → Prop) (φ : V → (V → Bool) → (V → Bool) → Prop)
    (W : List V) :=
  ∀ p q, sample G l Y Z ρ i p q → B p q → ∀ x ∈ W,
    ∃ r t, sample G l Y Z ρ i r t ∧ B r t ∧ (φ x r t ↔ ¬φ x p q) ∧
      ∀ y ∈ W, y ≠ x → (φ y r t ↔ φ y p q)

def faithful (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (i : Time)
    (B : (V → Bool) → (V → Bool) → Prop) (φ : V → (V → Bool) → (V → Bool) → Prop)
    (W : List V) :=
  ∀ p q r t, sample G l Y Z ρ i p q → sample G l Y Z ρ i r t → B p q → B r t →
    (∀ x ∈ W, φ x p q ↔ φ x r t) → p = r ∧ q = t

theorem inside (d : x ∉ W) (h : changes G l Y Z ρ i B φ (x::W))
    (e : ∀ p q r t, (φ x p q ↔ φ x r t) → C p q → C r t) :
    changes G l Y Z ρ i (fun p q => B p q ∧ C p q) φ W := by
  rintro p q b ⟨u,z⟩ y a
  obtain ⟨r,t,c,v,m,n⟩ := h p q b u y (.tail _ a)
  have k := n x (.head _) (fun g => d (g.symm ▸ a))
  exact ⟨r,t,c,⟨v,e _ _ _ _ k.symm z⟩,m,fun y a => n y (.tail _ a)⟩

theorem across (b : sample G l Y Z ρ i p q) (u : B p q)
    (h : changes G l Y Z ρ i B φ (x::W)) :
    (∃ r t, sample G l Y Z ρ i r t ∧ B r t ∧ φ x r t) ∧
    (∃ r t, sample G l Y Z ρ i r t ∧ B r t ∧ ¬φ x r t) := by
  obtain ⟨r,t,c,v,m,_⟩ := h p q b u x (.head _)
  by_cases z : φ x p q
  · exact ⟨⟨p,q,b,u,z⟩,⟨r,t,c,v,fun k => m.mp k z⟩⟩
  exact ⟨⟨r,t,c,v,m.mpr z⟩,⟨p,q,b,u,z⟩⟩

theorem bound (d : W.Nodup) (h : changes G l Y Z ρ i B φ W)
    (b : sample G l Y Z ρ i p q) (u : B p q) :
    (2:Int)^W.length ≤ tally G l Y Z ρ i B := by
  induction W generalizing B p q with
  | nil =>
    rw [List.length_nil,Int.pow_zero]
    exact CrossGate.lower b u
  | cons x W ih =>
    obtain ⟨y,z⟩ := List.nodup_cons.mp d
    obtain ⟨⟨r,t,c,m⟩,⟨s₀,u₀,o,g⟩⟩ := across b u h
    have v := ih z (inside (C := φ x) y h (fun _ _ _ _ e => e.mp)) c m
    have j := ih z (inside (C := fun p q => ¬φ x p q) y h (fun _ _ _ _ e => mt e.mpr)) o g
    have k : tally G l Y Z ρ i (fun p q => B p q ∧ φ x p q) +
        tally G l Y Z ρ i (fun p q => B p q ∧ ¬φ x p q) = tally G l Y Z ρ i B :=
      TinyFiber.separate _ _ _ _ _ B (φ x)
    rw [List.length_cons,Int.pow_succ]
    omega

end Xinghan.Joint.BinaryWidth
