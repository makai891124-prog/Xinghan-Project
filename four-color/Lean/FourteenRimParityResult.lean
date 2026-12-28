import FourteenRimParityThree

/-! 互补两核共享五处全同的因子。模三比较其余二的幂，相对自由度之和必为偶数。 -/

namespace Xinghan.Joint.RimParity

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

open BoundaryMass (divide left_sub)
open SingleSeat (atOne)
variable {σ : Seat → Bool} {i₄ : Seat} {X₀ : List (Face V) × List (Face V)}

open SingleSeat (weightAt)
variable {is js ks : List Seat} {P Q : (V → Bool) → Prop}

open BoundaryMass (gain)
open RimRank (degrees)
open Probes (silent)
variable {L : List (Edge V)} {a₀ b₀ d₀ n₀ : Nat} {ϑ : V → Bool}

open LayerBudget (valid real)

theorem common_factor {a b n : Nat} {c : Int}
    (r : (2 ^ a * c)%3 = ((2 : Int)^n)%3) (t : (2 ^ b * c)%3 = ((2 : Int)^n)%3) :
    (a + b)%2 = 0 := by
  rw [Int.mul_emod,parity,parity] at r t
  split at r <;> split at r <;> split at t <;> omega

theorem row (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    (2 ^ degrees (ts.flatMap sides) Y * constantWeight (s.erase v) ts Y)%3 =
      ((2 : Int) ^ (s.erase v).length)%3 := by
  rw [← RimRank.exact w u]
  exact congruent (w.supp.1.erase v) fun _ h => LayerBudget.scene w _ (u.subset h)

theorem even (w : Completion.scene G s v Y fs) (d : divide fs ts us) :
    (degrees (ts.flatMap sides) Y + degrees (us.flatMap sides) Y)%2 = 0 := by
  have a := row w (left_sub d)
  have b := row w (left_sub (BoundaryMass.symm d))
  rw [BoundaryMass.preserved w d] at a
  exact common_factor a b

theorem defect (w : Completion.scene G s v Y fs) (d : divide fs ts us) :
    (RimSpace.complete (ts.flatMap sides) (us.flatMap sides) Y ∧
      RimSpace.complete (us.flatMap sides) (ts.flatMap sides) Y) ∨
    degrees (ts.flatMap sides) Y + degrees (us.flatMap sides) Y ≤ 2 := by
  have a := RimSpace.exact w d
  have b := even w d
  by_cases k : degrees (ts.flatMap sides) Y + degrees (us.flatMap sides) Y = 4
  · exact .inl ⟨a.2.mp k,(RimSpace.exact w (BoundaryMass.symm d)).2.mp (by omega)⟩
  exact .inr (by omega)

end Xinghan.Joint.RimParity
