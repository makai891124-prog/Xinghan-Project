import FourteenComplementRimPair

/-! 一边能单独点亮一处，另一边它的左右邻点在整个核中都不可分。 -/

namespace Xinghan.Joint.ComplementRim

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

theorem at_seat (i : Seat) (ρ : Seat → Bool) :
    pair (atOne (next i)) ρ = one (ρ i) + one (ρ (next (next i))) := by
  cases i <;> simp [pair,five,atOne,next,one,Int.add_comm] <;> rfl

theorem agreement (i : Seat) (k : pair (atOne (next i)) ρ % 2 = 0) :
    ρ i = ρ (next (next i)) := by
  rw [at_seat] at k
  cases a : ρ i <;> cases b : ρ (next (next i)) <;> simp [a,b,one] at k ⊢

theorem lock (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (h : single (ts.flatMap sides) Y (next o)) :
    tied (us.flatMap sides) (Y o) (Y (next (next o))) := by
  obtain ⟨p,_,a,e⟩ :=
    (SingleSeat.available (OuterKernel.faces w (left_sub d))).mp h
  intro q b
  have k := orthogonal w d a b
  rw [e] at k
  exact agreement o k

theorem two (o : Seat) : o ≠ next (next o) := by cases o <;> intro h <;> contradiction

theorem neighbors (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (h : single (ts.flatMap sides) Y (next o)) :
    ¬single (us.flatMap sides) Y o ∧ ¬single (us.flatMap sides) Y (next (next o)) := by
  have b := lock w d h
  exact ⟨fun k => two o (k _ b).symm,fun k => two o (k _ fun p t => (b p t).symm)⟩

theorem forbidden (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (h : single (ts.flatMap sides) Y o) : ¬single (us.flatMap sides) Y (next o) :=
  fun k => (neighbors w (BoundaryMass.symm d) k).1 h

end Xinghan.Joint.ComplementRim
