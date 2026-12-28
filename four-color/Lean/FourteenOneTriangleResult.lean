import FourteenOneTriangleBudget

/-! 五个边界点中，被一张面锁住的点对数等于该面包含的外边条数，且只能为零或一。 -/

namespace Xinghan.Joint.OneTriangle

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

theorem all_hits (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) :
    fixedPairs (s.erase v) [f₁] Y = five (hit (sides f₁) Y) := by
  have q : inside (s.erase v) (sides f₁) :=
    LayerBudget.supported (LayerBudget.scene w _ u)
  have t (i j : Seat) : edgeSum (s.erase v) [f₁] (Y i) (Y j) =
      mark (tied (sides f₁) (Y i) (Y j)) := by
    simp only [edgeSum,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have k : fixedEdge (s.erase v) (sides f₁) (Y i) (Y j) ↔
        tied (sides f₁) (Y i) (Y j) :=
      ⟨TriangleRatio.to_global q (w.supp.1.erase v) (OuterKernel.rim w i)
        (OuterKernel.rim w j),fun h p _ k => h p k⟩
    rw [k]
  unfold fixedPairs
  simp only [t]
  have e (i : Seat) : mark (tied (sides f₁) (Y i) (Y (next (next i)))) = 0 := by
    simp [mark,diagonal w u i]
  simp only [e,five,hit,Int.add_zero]

theorem states (w : Completion.scene G s v Y fs) (u : f₁ ∈ fs) :
    (singles (sides f₁) Y = 3 ∧ five (hit (sides f₁) Y) = 1) ∨
      (singles (sides f₁) Y = 5 ∧ five (hit (sides f₁) Y) = 0) := by
  have a := three w u
  have b := budget w u
  have n (i) : 0 ≤ hit (sides f₁) Y i := marked _
  have t : 0 ≤ five (hit (sides f₁) Y) :=
    Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (n _) (n _)) (n _)) (n _)) (n _)
  omega

theorem negative (w : Completion.scene G s v Y fs) (d : divide fs [f₁] us) :
    gain (s.erase v) Y us [f₁] < 0 := by
  have t := TopLayer.odd w
  have k := BoundaryMass.length d
  simp only [List.length_cons,List.length_nil] at k
  have e : us.length % 2 = 0 := by omega
  rw [gain,ite_eq_left e,zero w d]
  have a := three w (f₁ := f₁) ((left_sub d).subset List.mem_cons_self)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact Int.mul_neg_of_neg_of_pos (by omega) (SingleSeat.positive _ _ _)

end Xinghan.Joint.OneTriangle
