import FourteenBoundaryMassCommon

/-! 把每批面连同余下的位置一起保留，证实左右投影都恰好按原有次数计重。 -/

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

def bothParts {α : Type} : List α → List (List α × List α)
  | [] => [([],[])]
  | x :: l => (bothParts l).map (fun k => (k.1,x::k.2)) ++
              (bothParts l).map (fun k => (x::k.1,k.2))

variable {P : List X × List X} {Φ : List X → Int}

theorem actual (u : P ∈ bothParts xs) : divide xs P.1 P.2 := by
  induction xs generalizing P with
  | nil =>
    simp only [bothParts,List.mem_singleton] at u
    subst P
    exact .empty
  | cons x l ih =>
    simp only [bothParts,List.mem_append,List.mem_map] at u
    rcases u with ⟨p,i,rfl⟩|⟨p,i,rfl⟩
    · exact .right (ih i)
    exact .left (ih i)

theorem first (xs : List X) (Φ : List X → Int) :
    acc (bothParts xs) (fun k => Φ k.1) = acc (parts xs) Φ := by
  induction xs generalizing Φ with
  | nil => rfl
  | cons x l ih =>
    have a := ih (fun t => Φ (x::t))
    specialize ih Φ
    simp only [bothParts,parts,acc,List.map_append,List.sum_append,List.map_map,
      Function.comp_def] at a ih ⊢
    rw [ih,a]

theorem second (xs : List X) (Φ : List X → Int) :
    acc (bothParts xs) (fun k => Φ k.2) = acc (parts xs) Φ := by
  induction xs generalizing Φ with
  | nil => rfl
  | cons x l ih =>
    have a := ih (fun t => Φ (x::t))
    specialize ih Φ
    simp only [bothParts,parts,acc,List.map_append,List.sum_append,List.map_map,
      Function.comp_def] at a ih ⊢
    rw [ih,a,Int.add_comm]

end Xinghan.Joint.BoundaryMass
