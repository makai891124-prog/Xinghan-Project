import FourteenFirstMassResult

/-! 取补只剩零张或一张时，整批核报告中四比一权必为零。 -/

namespace Xinghan.Joint.MiddleMass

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

open ComplementRim (signal)
open TopLayer (exterior)
variable {f₃ : Face V}

open OneTriangle (hit)

open FirstMass (base hits bill low)

theorem other (u : ts.Sublist fs) : ∃ us, divide fs ts us := by
  induction u with
  | slnil => exact ⟨[],.empty⟩
  | cons _ _ ih =>
    obtain ⟨us,k⟩ := ih
    exact ⟨_,.right k⟩
  | cons_cons _ _ ih =>
    obtain ⟨us,k⟩ := ih
    exact ⟨_,.left k⟩

theorem top (w : Completion.scene G s v Y fs) (u : ts.Sublist fs)
    (h : fs.length < ts.length + 2) :
    localWeight (s.erase v) ts (minority Y) = 0 := by
  obtain ⟨us,k⟩ := other u
  have e := BoundaryMass.length k
  have r : us.length < 2 := by omega
  cases us with
  | nil =>
    have v : ts = fs := u.eq_of_length (by simp at e; omega)
    rw [v,TopLayer.invisible w]
  | cons f us =>
    have a : us = [] := List.eq_nil_of_length_eq_zero (by simp at r; omega)
    subst us
    rw [SingleSeat.exact w u,OneTriangle.zero w (BoundaryMass.symm k),Int.zero_mul]

noncomputable def signedAt (s : List V) (Y : Seat → V) (ts : List (Face V)) :=
  (-1 : Int) ^ ts.length * localWeight s ts (minority Y)

noncomputable def start (s : List V) (Y : Seat → V) (ts : List (Face V)) :=
  if ts.length < 2 then signedAt s Y ts else 0

theorem first (l : List V) (Y : Seat → V) (fs : List (Face V)) :
    acc (parts fs) (start l Y) = low l fs Y := by
  induction fs with
  | nil => simp [parts,acc,start,signedAt,low]
  | cons f fs ih =>
    have a : acc (parts fs) (fun ts => start l Y (f::ts)) = -bill l Y f := by
      rw [PartialSum.empty_only fs _ (by intro x l; simp [start]; omega)]
      simp [bill,start,signedAt]
    rw [FixedFace.step,acc,sum_add]
    unfold low at ih ⊢
    simp only [acc,List.map_cons,List.sum_cons] at a ih ⊢
    omega

end Xinghan.Joint.MiddleMass
