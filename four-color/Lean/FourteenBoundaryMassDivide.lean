import FourteenBoundaryMassFactors

/-! 按出现位置把同一张表分到左右两边。无需假定条目互异即可交换取补前后的整个求和。 -/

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

inductive divide {α : Type} : List α → List α → List α → Prop
  | empty : divide [] [] []
  | left {x : α} {a b l : List α} : divide l a b → divide (x :: l) (x :: a) b
  | right {x : α} {a b l : List α} : divide l a b → divide (x :: l) a (x :: b)

variable {ys zs : List X} {F H₁ : List X → Int}

theorem symm (h : divide xs ys zs) : divide xs zs ys := by
  induction h with
  | empty => exact .empty
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem left_sub (h : divide xs ys zs) : ys.Sublist xs := by
  induction h with
  | empty => exact .slnil
  | left _ ih => exact .cons_cons _ ih
  | right _ ih => exact .cons _ ih

theorem length (h : divide xs ys zs) : xs.length = ys.length + zs.length := by
  induction h with
  | empty => rfl
  | left _ ih | right _ ih => simp only [List.length_cons]; omega

theorem sign_change (h : divide xs ys zs) (k : xs.length % 2 = 1) :
    (-1 : Int) ^ ys.length = - (-1 : Int) ^ zs.length := by
  have a := length h
  rw [← SignedSum.sign,← SignedSum.sign,phase,phase]
  split <;> split <;> omega

theorem reflect (xs : List X) (F H₁ : List X → Int)
    (h : ∀ ys zs, divide xs ys zs → F ys = H₁ zs) :
    acc (parts xs) F = acc (parts xs) H₁ := by
  induction xs generalizing F H₁ with
  | nil => simpa only [parts,acc,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
      using h [] [] .empty
  | cons x xs ih =>
    rw [FixedFace.step,FixedFace.step]
    apply ih
    intro ys zs d
    rw [h _ _ (.left d),h _ _ (.right d),Int.add_comm]

theorem add (h : divide fs ts us) (W : V → V → Int) :
    total (fs.flatMap sides) W = total (ts.flatMap sides) W + total (us.flatMap sides) W := by
  induction h with
  | empty => rfl
  | left _ ih | right _ ih => simp only [List.flatMap_cons,total_append,ih]; omega

end Xinghan.Joint.BoundaryMass
