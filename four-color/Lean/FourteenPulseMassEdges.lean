import FourteenPulseMassCount

/-! 相邻点同色的两格不重叠。固定的点只落在一个格子，确实有正权的格子来自一份完整着色。 -/

namespace Xinghan.Joint.PulseMass

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

theorem diff (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (B : (V → Bool) → (V → Bool) → Prop) :
    count G l Y Z ρ B + count G l Y Z ρ (fun p q => ¬B p q) = mass G l Y Z ρ := by
  unfold count mass
  rw [plus]
  refine change fun p _ => ?_
  rw [plus]
  refine change fun q _ => ?_
  by_cases h : B p q <;> simp [mark,live,h]

theorem positive (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) :
    0 < mass G l Y Z ρ ↔ ∃ p ∈ switchCube l, ∃ q ∈ switchCube l, live G Y Z ρ p q := by
  unfold mass
  rw [SignedSum.positive (fun _ _ => SignedSum.nn fun _ _ => marked _)]
  simp only [live,SignedSum.positive (fun _ _ => marked _),SignedSum.yes]

theorem exclusive (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (e : G.edge x y) (c : Color) :
    cell G l Y Z ρ x c + cell G l Y Z ρ y c ≤ mass G l Y Z ρ := by
  unfold cell count mass
  rw [plus]
  refine PhaseMass.mono fun p _ => ?_
  rw [plus]
  refine PhaseMass.mono fun q _ => ?_
  change _ ≤ mark (live G Y Z ρ p q)
  by_cases k : live G Y Z ρ p q
  · have u := LongChain.read k.1.ok _ _ e
    change (p x,q x) ≠ (p y,q y) at u
    by_cases a : (p x,q x) = c
    · have b : (p y,q y) ≠ c := fun t => u (a.trans t.symm)
      simp [mark,k,a,b]
    simp [mark,a,k]
    split <;> omega
  simp [mark,k]

theorem known (l : List V) (h : ∀ p q, live G Y Z ρ p q → (p x,q x) = c₁)
    (c : Color) : cell G l Y Z ρ x c = if c₁ = c then mass G l Y Z ρ else 0 := by
  by_cases u : c₁ = c
  · rw [ite_eq_left u]
    refine change fun p _ => change fun q _ => ?_
    have a : (live G Y Z ρ p q ∧ (p x,q x) = c) ↔ live G Y Z ρ p q :=
      ⟨And.left,fun k => ⟨k,(h _ _ k).trans u⟩⟩
    exact congrArg mark (propext a)
  rw [ite_eq_right u]
  refine SignedSum.zero fun p _ => SignedSum.zero fun q _ => ?_
  have t : ¬(live G Y Z ρ p q ∧ (p x,q x) = c) := fun ⟨k,e⟩ => u ((h _ _ k).symm.trans e)
  simp [mark,t]

end Xinghan.Joint.PulseMass
