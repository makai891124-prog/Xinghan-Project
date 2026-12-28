import FourteenSingleSeatWeight

/-! 五位的符号和确定少数位置。只翻指定的一位，翻后全同恰好表示翻前那一位独异。 -/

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

def score (ρ : Seat → Bool) := five (fun i => FiveMoment.spin (ρ i))

theorem sign (b : Bool) : FiveMoment.spin b = -1 ∨ FiveMoment.spin b = 1 := by cases b <;> simp [FiveMoment.spin]

theorem range (ρ : Seat → Bool) : -5 ≤ score ρ ∧ score ρ ≤ 5 ∧ (score ρ)%2 = 1 := by
  have a := sign (ρ .p)
  have b := sign (ρ .q)
  have c := sign (ρ .r)
  have d := sign (ρ .s)
  have e := sign (ρ .t)
  simp only [score,five]
  omega

theorem extreme : plain ρ ↔ score ρ = 5 ∨ score ρ = -5 := by
  constructor
  · intro h
    have a := sign (ρ .p)
    unfold plain at h
    simp only [score,five,h]
    omega
  intro h j
  have a := sign (ρ .p)
  have b := sign (ρ .q)
  have c := sign (ρ .r)
  have d := sign (ρ .s)
  have e := sign (ρ .t)
  apply FiveMoment.spin_inj
  simp only [score,five] at h
  cases j <;> omega

theorem changed (ρ : Seat → Bool) (o : Seat) :
    score (fun i => ρ i ^^ atOne o i) = score ρ - 2 * FiveMoment.spin (ρ o) := by
  cases o <;> simp [score,five,atOne,show ∀ b : Bool, FiveMoment.spin (!b) = -FiveMoment.spin b from
    fun b => by cases b <;> rfl] <;> omega

theorem criterion : alone o ρ ↔ score ρ = -3 * FiveMoment.spin (ρ o) := by
  have t : alone o ρ ↔ plain (fun i => ρ i ^^ atOne o i) := by
    rw [← change o]
    simp
  rw [t,extreme,changed]
  have := sign (ρ o)
  have := range ρ
  omega

end Xinghan.Joint.SingleSeat
