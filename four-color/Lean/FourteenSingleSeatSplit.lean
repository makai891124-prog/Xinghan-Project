import FourteenSingleSeatScore

/-! 四比一标记分解为五个互斥位置的标记，保留内部实现的重数。 -/

namespace Xinghan.Joint.SingleSeat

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)

open TriangleRatio (free)
open FaceExpansion (weight signed partition)
variable {f₂ : Face V}

open IndependentFields (completions)
open FiveMoment (level minority)
open FiveProbes (five)
open Xinghan.Shadow (next)
variable {F₁ : (V → Bool) → Int}

open Xinghan.Fixed (pos)
open Xinghan.Shadow (atSeat)
open TriangleRatio (fixedEdge)
open MarkedFaces (fixedPairs edgeSum)
variable {us vs : List (Face V)} {i₁ i₂ i₃ : Seat}


open DiskDual (diff)
open CornerSum (Weave along)
open KernelThreads (family weave fields corner pattern)
variable {I R : Type} {χ₁ : R → Int} {π : R → Bool}
  {φ : I → V → Bool} {ψ : I → V → V → Int}
  {C₀ : Weave R V fs D} {ρ τ : Seat → Bool}

open OuterKernel (trace compatible realized full)
open MarkedFaces (localWeight)
open FiveMoment (spin)
variable {p₁ : Seat → Bool} {A B : Seat → Int} {o : Seat} {m b : Bool}

theorem seats (ρ : Seat → Bool) :
    five (fun o => mark (alone o ρ)) = mark (score ρ = 3 ∨ score ρ = -3) := by
  have h (o : Seat) :
      2 * mark (alone o ρ) =
        if score ρ = 3 then 1 - FiveMoment.spin (ρ o)
        else if score ρ = -3 then 1 + FiveMoment.spin (ρ o) else 0 := by
    rw [criterion]
    have a := sign (ρ o)
    simp only [mark]
    split <;> split <;> (try split) <;> omega
  have a := h .p
  have b := h .q
  have c := h .r
  have d := h .s
  have e := h .t
  have g : score ρ = FiveMoment.spin (ρ .p) + FiveMoment.spin (ρ .q) + FiveMoment.spin (ρ .r) +
    FiveMoment.spin (ρ .s) + FiveMoment.spin (ρ .t) := rfl
  by_cases i : score ρ = 3
  · simp only [i,ite_true] at a b c d e
    simp only [five,show mark (score ρ = 3 ∨ score ρ = -3) = 1 by simp [mark,i]]
    omega
  by_cases j : score ρ = -3
  · simp [j] at a b c d e
    simp only [five,show mark (score ρ = 3 ∨ score ρ = -3) = 1 by simp [mark,j]]
    omega
  simp only [i,j,ite_false] at a b c d e
  simp only [five,show mark (score ρ = 3 ∨ score ρ = -3) = 0 by simp [mark,i,j]]
  omega

theorem reads (l : List V) (ts : List (Face V)) (Y : Seat → V) :
    localWeight l ts (minority Y) = five (weightAt l ts Y) := by
  have h : minority Y = fun p => five (fun o => mark (alone o (trace Y p))) :=
    funext fun p => (seats (trace Y p)).symm
  rw [h]
  simp only [weightAt,five,MarkedFaces.linear]

end Xinghan.Joint.SingleSeat
