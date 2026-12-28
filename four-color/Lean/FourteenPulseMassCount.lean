import FourteenPulseFieldResult

/-! 先固定外圈和五位联合读数，再计数整图实现。每份实现按相对四色恰好落入一个格子。 -/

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

def live (G : Graph V) (Y Z : Seat → V) (ρ : Seat → Bool) (p q : V → Bool) :=
  state G Y p q ∧ phase Z p q = ρ

noncomputable def count (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (B : (V → Bool) → (V → Bool) → Prop) :=
  acc (switchCube l) (fun p => acc (switchCube l) fun q => mark (live G Y Z ρ p q ∧ B p q))

noncomputable def cell (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (x : V) (c : Color) :=
  count G l Y Z ρ fun p q => (p x,q x) = c

theorem nonnegative (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (x : V) (c : Color) : 0 ≤ cell G l Y Z ρ x c :=
  SignedSum.nn fun _ _ => SignedSum.nn fun _ _ => marked _

theorem plus (s₀ : List X) (F H : X → Int) :
    acc s₀ F + acc s₀ H = acc s₀ (fun x => F x + H x) := by
  induction s₀ with
  | nil => rfl
  | cons x xs ih =>
    simp only [acc,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem spread (P : Prop) (c : Color) :
    mark (P ∧ c = cA) + mark (P ∧ c = cB) + mark (P ∧ c = cC) +
      mark (P ∧ c = cD) = mark P := by
  rcases c with ⟨x,y⟩
  by_cases h : P <;> cases x <;> cases y <;> simp [mark,h,cA,cB,cC,cD]

theorem sum (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool) (x : V) :
    cell G l Y Z ρ x cA + cell G l Y Z ρ x cB +
      cell G l Y Z ρ x cC + cell G l Y Z ρ x cD = mass G l Y Z ρ := by
  unfold cell count mass
  rw [plus,plus,plus]
  refine change fun p _ => ?_
  rw [plus,plus,plus]
  exact change fun q _ => spread (live G Y Z ρ p q) (p x,q x)

theorem occurs (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (B : (V → Bool) → (V → Bool) → Prop) :
    0 < count G l Y Z ρ B ↔
      ∃ p ∈ switchCube l, ∃ q ∈ switchCube l, live G Y Z ρ p q ∧ B p q := by
  unfold count
  rw [SignedSum.positive (fun _ _ => SignedSum.nn fun _ _ => marked _)]
  simp only [SignedSum.positive (fun _ _ => marked _),SignedSum.yes]

end Xinghan.Joint.PulseMass
