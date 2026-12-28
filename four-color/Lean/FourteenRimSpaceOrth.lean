import FourteenRimRankResult

/-! 在同一支撑上用一张交替形式检验一批报告。交换求和次序，精确计算所有正交的二值场数量。 -/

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

noncomputable def joint (s : List V) (D L : List (Edge V)) :=
  acc (switchCube s) (fun p => mark (kernel D p ∧ kernel L p))

noncomputable def orth (s : List V) (D L : List (Edge V)) :=
  acc (switchCube s) (fun q => mark (silent s D (form L q)))

theorem scalar (nd : s.Nodup) (a : inside s L) (D : List (Edge V)) :
    size s D * orth s D L = 2 ^ s.length * joint s D L := by
  unfold orth joint
  rw [← SignedSum.factor,← SignedSum.factor]
  simp only [← Probes.eliminate nd (Alternating.char L _)]
  rw [exchange]
  apply SignedSum.change
  intro p _
  have h : (fun q => form L q p * mark (kernel D p)) =
      (fun q => mark (kernel D p) * form L p q) := by
    funext q
    rw [Alternating.exchanged,Int.mul_comm]
  rw [h,SignedSum.factor,Alternating.scalar a nd]
  by_cases k : kernel D p <;> simp [mark,k]

def canMatch (s : List V) (D L : List (Edge V)) (q : V → Bool) :=
  ∃ p ∈ switchCube s, kernel D p ∧ kernel L (shift p q)

noncomputable def reach (s : List V) (D L : List (Edge V)) :=
  acc (switchCube s) (fun q => mark (canMatch s D L q))

theorem association (p q t : V → Bool) : shift (shift p t) q = shift (shift p q) t := by
  funext x
  simp [shift,Bool.xor_comm,Bool.xor_left_comm]

theorem fiber (nd : s.Nodup) (D L : List (Edge V)) (q : V → Bool) :
    acc (switchCube s) (fun p => mark (kernel D p ∧ kernel L (shift p q))) =
      joint s D L * mark (canMatch s D L q) := by
  by_cases h : canMatch s D L q
  · rw [show mark (canMatch s D L q) = 1 by simp [mark,h],Int.mul_one]
    obtain ⟨p,m,k,r⟩ := h
    rw [← translate nd m]
    unfold joint
    apply SignedSum.change
    intro t _
    rw [association p q t,Probes.shift_kernel k,Probes.shift_kernel r]
  rw [show mark (canMatch s D L q) = 0 by simp [mark,h],Int.mul_zero]
  apply SignedSum.zero
  intro p m
  have r : ¬(kernel D p ∧ kernel L (shift p q)) := fun a => h ⟨p,m,a⟩
  simp [mark,r]

end Xinghan.Joint.RimSpace
