import FourteenRimSpaceOrth

/-! 可匹配的边界记录和正交的边界记录之间有精确的包含与计数关系。 -/

namespace Xinghan.Joint.RimSpace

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

theorem scale (nd : s.Nodup) (D L : List (Edge V)) :
    size s D * size s L = joint s D L * reach s D L := by
  unfold reach
  rw [← SignedSum.factor]
  simp only [← fiber nd]
  rw [exchange]
  change acc _ (fun p => mark (kernel D p)) * size s L = _
  rw [Int.mul_comm,← SignedSum.factor]
  apply SignedSum.change
  intro p m
  by_cases h : kernel D p
  · simp only [h,true_and,mark,ite_true,Int.mul_one]
    exact (translate nd m (fun q => if kernel L q then (1 : Int) else 0)).symm
  simp only [show mark (kernel D p) = 0 by simp [mark,h],Int.mul_zero]
  exact (SignedSum.zero fun q _ => by simp [mark,h]).symm

def paired (s : List V) (D E L : List (Edge V)) :=
  ∀ p ∈ switchCube s, kernel D p → silent s E (form L p)

theorem subset (nd : s.Nodup) (a : inside s L) (b : paired s D E L)
    (h : canMatch s D L q) : silent s E (form L q) := by
  obtain ⟨p,m,k,r⟩ := h
  intro t n u
  have e := (Alternating.iff_kernel a nd _).mp r t n
  rwa [Alternating.split_left,b p m k t n,Int.one_mul] at e

theorem compare (nd : s.Nodup) (a : inside s L) (b : paired s D E L) :
    reach s D L ≤ orth s E L ∧
    (reach s D L = orth s E L ↔ ∀ q ∈ switchCube s,
      silent s E (form L q) → canMatch s D L q) := by
  let r := fun q => mark (silent s E (form L q)) - mark (canMatch s D L q)
  have e (q : V → Bool) (_ : q ∈ switchCube s) : 0 ≤ r q := by
    by_cases h : canMatch s D L q
    · simp [r,mark,h,subset nd a b h]
    simp only [r,show mark (canMatch s D L q) = 0 by simp [mark,h],Int.sub_zero]
    exact marked _
  have t : acc (switchCube s) (fun q => r q + mark (canMatch s D L q)) = orth s E L := by
    simp [r,orth]
  rw [acc,sum_add] at t
  change acc (switchCube s) r + reach s D L = orth s E L at t
  have z := SignedSum.positive e
  have k := SignedSum.nn e
  refine ⟨by omega,fun l q m h => ?_,fun h => ?_⟩
  · apply Classical.byContradiction
    intro f
    have := z.mpr ⟨q,m,by simp [r,mark,h,f]⟩
    omega
  apply SignedSum.change
  intro q m
  rw [show canMatch s D L q ↔ silent s E (form L q) from ⟨subset nd a b,h q m⟩]

end Xinghan.Joint.RimSpace
