import FourteenFirstMassHits

/-! 把所有单选项加起来。面数记作 m，这一层与空层合计为(5/4)(3−m) 倍基准。 -/

namespace Xinghan.Joint.FirstMass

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

theorem constant (xs : List X) (k : Int) :
    acc xs (fun _ => k) = (xs.length : Int) * k := by
  induction xs with
  | nil => simp [acc]
  | cons _ _ ih =>
    simp only [acc,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.add_mul,Int.one_mul] at ih ⊢
    omega

theorem length (w : Completion.scene G s v Y fs) : 5 ≤ fs.length := by
  have h (f) (u : f ∈ fs) : 0 ≤ 1 - hits Y f := by
    unfold hits
    rcases OneTriangle.states w u with ⟨_,b⟩|⟨_,b⟩ <;> omega
  have k := SignedSum.nn h
  have t : acc fs (fun f => 1 - hits Y f + hits Y f) = acc fs (fun _ => 1) := by simp
  rw [constant,acc,sum_add] at t
  have g := sum w
  unfold acc at k g
  omega

theorem bill_sum (w : Completion.scene G s v Y fs) :
    4 * acc fs (bill (s.erase v) Y) = (5 * fs.length + 5 : Int) * base (s.erase v) fs := by
  have g : acc fs (fun f => 4 * bill (s.erase v) Y f) =
      acc fs (fun f => base (s.erase v) fs * (5 + hits Y f)) := by
    apply SignedSum.change
    intro f u
    rw [fixed w u,Int.mul_comm]
  rw [SignedSum.factor,SignedSum.factor,acc,acc,sum_add] at g
  have b := constant fs 5
  have t := sum w
  rw [acc] at b t
  rw [acc,g,b,t]
  grind only

noncomputable def low (s : List V) (fs : List (Face V)) (Y : Seat → V) :=
  localWeight s [] (minority Y) - acc fs (bill s Y)

theorem exact (w : Completion.scene G s v Y fs) :
    4 * low (s.erase v) fs Y = 5 * (3 - (fs.length : Int)) * base (s.erase v) fs := by
  rw [low,empty w,Int.mul_sub,bill_sum w]
  grind only

theorem loss (w : Completion.scene G s v Y fs) : low (s.erase v) fs Y < 0 := by
  have k : 5 * (3 - (fs.length : Int)) < 0 := by have := length w; omega
  have b : 0 < base (s.erase v) fs := Alternating.exists_zero _ _
  have t := Int.mul_neg_of_neg_of_pos k b
  rw [← exact w] at t
  omega

end Xinghan.Joint.FirstMass
