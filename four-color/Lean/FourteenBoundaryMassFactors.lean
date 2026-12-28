import FourteenSingleSeatResult

/-! 把平方权在每个单独的选面项里拆开，精确保留不能补成四色的全同边界项。 -/

namespace Xinghan.Joint.BoundaryMass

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

open SingleSeat (single singles plain alone constantWeight score)
open MarkedFaces (surplus mass)
open TopLayer (adjustedWeight)
variable {ts' : List (Face V)} {m₁ m₂ : Int}

theorem three_values (ρ : Seat → Bool) :
    score ρ * score ρ - 1 =
      8 * mark (score ρ = 3 ∨ score ρ = -3) + 24 * mark (plain ρ) := by
  have h := SingleSeat.range ρ
  have t : score ρ = -5 ∨ score ρ = -3 ∨ score ρ = -1 ∨
      score ρ = 1 ∨ score ρ = 3 ∨ score ρ = 5 := by omega
  rw [SingleSeat.extreme]
  rcases t with e|e|e|e|e|e <;> simp [mark,e]

theorem split (Y : Seat → V) (p : V → Bool) :
    surplus Y p = 8 * minority Y p + 24 * mark (plain (trace Y p)) :=
  three_values (trace Y p)

theorem adjusted (nd : l.Nodup) (ts : List (Face V)) (Y : Seat → V) :
    adjustedWeight l ts Y =
      4 * localWeight l ts (minority Y) + 12 * constantWeight l ts Y := by
  have k := MarkedFaces.per_set nd ts Y
  have h : surplus Y = fun p => 8 * minority Y p + 24 * mark (plain (trace Y p)) := funext (split Y)
  rw [h,MarkedFaces.linear,MarkedFaces.scaled,MarkedFaces.scaled] at k
  unfold adjustedWeight constantWeight
  omega

theorem factors (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    adjustedWeight (s.erase v) ts Y =
      4 * (singles (ts.flatMap sides) Y + 3) * constantWeight (s.erase v) ts Y := by
  rw [adjusted (w.supp.1.erase _),SingleSeat.exact w u]
  grind only

end Xinghan.Joint.BoundaryMass
