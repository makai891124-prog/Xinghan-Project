import FourteenBoundaryMassDivide

/-! 取补只改变外五环。两核共有的向量恰好是其中边界全同的那些，因而其权可逐对抵消。 -/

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

theorem rows (h : divide fs ts us) (W : V → V → Int) (x : V) :
    row (fs.flatMap sides) W x =
      row (ts.flatMap sides) W x + row (us.flatMap sides) W x := add h _

theorem common (w : Completion.scene G s v Y fs) (h : divide fs ts us)
    (k : kernel (ts.flatMap sides) p) :
    kernel (us.flatMap sides) p ↔ plain (trace Y p) := by
  change _ ↔ ∀ i, p (Y i) = p (Y .p)
  rw [← TopLayer.constant w]
  constructor
  · intro f x
    have a := k x
    have b := f x
    rw [rows h]
    omega
  intro f x
  have a := k x
  have b := f x
  rw [rows h] at b
  omega

theorem preserved (w : Completion.scene G s v Y fs) (h : divide fs ts us) :
    constantWeight l ts Y = constantWeight l us Y := by
  unfold constantWeight localWeight
  apply SignedSum.change
  intro p _
  by_cases a : plain (trace Y p)
  · have k : kernel (ts.flatMap sides) p ↔ kernel (us.flatMap sides) p :=
      ⟨fun b => (common w h b).mpr a,fun b => (common w (symm h) b).mpr a⟩
    rw [k]
  simp [mark,a]

theorem zero (w : Completion.scene G s v Y fs) (l : List V) :
    acc (parts fs) (fun ts => (-1 : Int) ^ ts.length * constantWeight l ts Y) = 0 := by
  let F := fun ts : List (Face V) => (-1 : Int) ^ ts.length * constantWeight l ts Y
  have r : acc (parts fs) F = acc (parts fs) (fun us => -1 * F us) := by
    apply reflect
    intro ts us h
    simp only [F,preserved (l := l) w h,sign_change h (TopLayer.odd w),Int.neg_mul,Int.one_mul]
  rw [SignedSum.factor] at r
  change acc (parts fs) F = 0
  omega

end Xinghan.Joint.BoundaryMass
