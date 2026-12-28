import FourteenRimSpaceSixteen

/-! 边界的两个可实现空间共用四份相对自由度。乘法和等号条件均在整数中比较，不引入除法。 -/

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

theorem volume (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    reach (s.erase v) (ts.flatMap sides) (fs.flatMap sides) =
      2 ^ degrees (ts.flatMap sides) Y * size (s.erase v) (fs.flatMap sides) := by
  have t := scale (w.supp.1.erase v) (ts.flatMap sides) (fs.flatMap sides)
  rw [joint_faces w] at t
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (SingleSeat.positive (s.erase v) ts Y))
  rw [← t,← show weight (s.erase v) ts = size (s.erase v) (ts.flatMap sides) from rfl,
    RimRank.exact w u]
  ac_rfl

theorem dual (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    2 ^ degrees (ts.flatMap sides) Y *
      orth (s.erase v) (ts.flatMap sides) (fs.flatMap sides) =
      2 ^ 4 * size (s.erase v) (fs.flatMap sides) := by
  have t := scalar (w.supp.1.erase v) (MarkedFaces.disk_support w) (ts.flatMap sides)
  have r := RimRank.exact w u
  unfold weight at r
  rw [joint_faces w,r,sixteen w] at t
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (SingleSeat.positive (s.erase v) ts Y))
  change _ = 16 * _ * _
  rw [← t]
  ac_rfl

theorem inject {a b : Nat} (h : (2 : Int)^a = 2^b) : a = b := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro k
    have := Int.pow_lt_pow_of_lt (a := 2) (by decide) k
    omega
  apply Nat.le_of_not_lt
  intro k
  have := Int.pow_lt_pow_of_lt (a := 2) (by decide) k
  omega

theorem budget {a b : Nat} {r t z : Int} (e : r = 2 ^ a * z)
    (f : 2 ^ b * t = 2 ^ 4 * z) (p : 0 < z) (h : r ≤ t) :
    a + b ≤ 4 ∧ (a + b = 4 ↔ r = t) := by
  have c : 0 < (2 : Int) ^ b := Int.pow_pos (by decide)
  have y : 2 ^ b * r = 2 ^ (a+b) * z := by rw [e,Int.pow_add]; ac_rfl
  constructor
  · have l := (Int.mul_le_mul_left c).mpr h
    rw [f,y,Int.mul_le_mul_right p] at l
    exact Nat.le_of_not_lt fun k => Int.not_le.mpr (Int.pow_lt_pow_of_lt (by decide) k) l
  refine ⟨fun k => ?_,fun k => ?_⟩
  · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt c)
    rw [y,f,k]
  apply inject
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt p)
  rw [← f,← y,k]

end Xinghan.Joint.RimSpace
