import FourteenAngleCountCount

/-! 用双重计数核查关系的两侧。只在支撑内的报告和实际出现的标签上谈唯一性。 -/

namespace Xinghan.Joint.AngleCount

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

open OuterKernel (trace)
variable {P₀ Q₀ : V → V → V → Prop}

open CornerPath (Slot joined value classes)
open CornerPath.Slot (first last)
variable {i₀ j₀ k₀ : Slot V} {A₀ B₀ : Slot V → Bool} {os : List (Slot V)}

variable {M N : Weave Bool V fs D} {V₀ : Type} {v₀ : V₀} {j₁ : Seat}

open AngleField (represents readAs sameOn)
open SingleSeat (plain constantWeight)
variable {Λ : Type} {K : List Λ} {a₁ b₁ : Λ} {κ μ : Λ → Bool} {δ : Bool}

theorem filtered (s : List V) (K : List Λ) (n : s.Nodup) (nd : K.Nodup)
    (P : (V → Bool) → Prop) (F : (Λ → Bool) → Prop) (R : (Λ → Bool) → (V → Bool) → Prop)
    (required : ∀ k ∈ switchCube K, ∀ p ∈ switchCube s, R k p → P p ∧ F k)
    (fromLeft : ∀ k ∈ switchCube K, F k → ∃ p ∈ switchCube s,
      R k p ∧ ∀ q ∈ switchCube s, R k q → q = p)
    (fromRight : ∀ p ∈ switchCube s, P p →
      ∃ k ∈ switchCube K, R k p ∧ ∀ t ∈ switchCube K, R t p → t = k) :
    acc (switchCube s) (fun p => mark (P p)) = acc (switchCube K) (fun k => mark (F k)) := by
  let W := fun p k => mark (R k p)
  have left : acc (switchCube s) (fun p => mark (P p)) =
      acc (switchCube s) (fun p => acc (switchCube K) (W p)) := by
    apply SignedSum.change
    intro p m
    by_cases h : P p
    · obtain ⟨k,u,r,a⟩ := fromRight p m h
      rw [show mark (P p) = 1 by simp [mark,h]]
      exact (single (Xinghan.Fixed.cube_nodup nd) (fun t => R t p) k u r a).symm
    rw [show mark (P p) = 0 by simp [mark,h]]
    symm
    apply SignedSum.zero
    intro k u
    have t : ¬R k p := fun r => h (required k u p m r).1
    simp [W,mark,t]
  rw [left,exchange]
  apply SignedSum.change
  intro k u
  by_cases a : F k
  · obtain ⟨p,m,h,t⟩ := fromLeft k u a
    rw [show mark (F k) = 1 by simp [mark,a]]
    exact single (Xinghan.Fixed.cube_nodup n) (R k) p m h t
  rw [show mark (F k) = 0 by simp [mark,a]]
  apply SignedSum.zero
  intro p m
  have t : ¬R k p := fun r => a (required k u p m r).2
  simp [W,mark,t]

theorem sum_both (s : List V) (K : List Λ) (n : s.Nodup) (nd : K.Nodup)
    (P : (V → Bool) → Prop) (R : (Λ → Bool) → (V → Bool) → Prop)
    (required : ∀ k ∈ switchCube K, ∀ p ∈ switchCube s, R k p → P p)
    (fromLeft : ∀ k ∈ switchCube K, ∃ p ∈ switchCube s,
      R k p ∧ ∀ q ∈ switchCube s, R k q → q = p)
    (fromRight : ∀ p ∈ switchCube s, P p →
      ∃ k ∈ switchCube K, R k p ∧ ∀ t ∈ switchCube K, R t p → t = k) :
    acc (switchCube s) (fun p => mark (P p)) = 2 ^ K.length := by
  have h := filtered s K n nd P (fun _ => True) R
    (fun a b p m r => ⟨required a b p m r,trivial⟩) (fun a b _ => fromLeft a b) fromRight
  simpa only [mark,ite_true,Alternating.constant K nd] using h

end Xinghan.Joint.AngleCount
