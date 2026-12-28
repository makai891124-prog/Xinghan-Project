import FourteenFixedFaceResult

/-! 按被选面数把总和准确截开，不把前几层的正余量当成全体的正余量。 -/

namespace Xinghan.Joint.PartialSum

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

open LayerBudget (valid real singles pairs)
variable {us vs : List (Face V)}


noncomputable def truncated (s : List V) (fs : List (Face V)) :=
  acc (parts fs) (fun ts => if ts.length ≤ 2 then signed s ts else 0)

noncomputable def higher (s : List V) (fs : List (Face V)) :=
  acc (parts fs) (fun ts => if 2 < ts.length then signed s ts else 0)

theorem together (s : List V) (fs : List (Face V)) :
    partition s fs = truncated s fs + higher s fs := by
  rw [partition,truncated,higher,acc,acc,acc,← sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  by_cases h : t.length ≤ 2
  · simp [h,Nat.not_lt.mpr h]
  simp [h,Nat.lt_of_not_le h]

theorem empty_only (xs : List X) (f : List X → Int) (h : ∀ x l, f (x::l) = 0) :
    acc (parts xs) f = f [] := by
  induction xs with
  | nil => simp [acc,parts]
  | cons x xs ih =>
    rw [FixedFace.step]
    simp only [h,Int.add_zero,ih]

theorem row (s : List V) (f : Face V) (fs : List (Face V)) :
    acc (parts fs) (fun ts => if (f::ts).length ≤ 2 then signed s (f::ts) else 0) =
      - weight s [f] + acc fs (fun g => weight s [f,g]) := by
  induction fs with
  | nil => simp [parts,acc,signed]
  | cons g fs ih =>
    rw [FixedFace.step,acc,sum_add]
    rw [acc] at ih
    rw [ih]
    have k : acc (parts fs) (fun ts => if (f::g::ts).length ≤ 2 then signed s (f::g::ts) else 0)
        = weight s [f,g] := by
      rw [empty_only fs _ (by intro a b; simp)]
      simp [signed]
    unfold acc at k
    rw [k]
    simp only [acc,List.map_cons,List.sum_cons]
    omega

theorem first_three (s : List V) (fs : List (Face V)) :
    truncated s fs = weight s [] - singles s fs + pairs s fs := by
  induction fs with
  | nil => simp [truncated,signed,parts,acc,singles,pairs]
  | cons f fs ih =>
    rw [truncated,FixedFace.step,acc,sum_add]
    have h := row s f fs
    simp only [truncated,acc] at ih h
    rw [ih,h,pairs]
    change _ = weight s [] - (weight s [f] + singles s fs) + _
    unfold acc
    omega

theorem residual (nd : s.Nodup) (r : real s fs) :
    3 * weight s [] + 8 * higher s fs ≤ 8 * partition s fs := by
  rw [together,first_three]
  have h := LayerBudget.excess nd r
  omega

end Xinghan.Joint.PartialSum
