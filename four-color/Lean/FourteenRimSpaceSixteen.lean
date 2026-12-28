import FourteenRimSpaceMatch

/-! 全选核正是五处边界全同的报告。空选时相对第一处有四个任意位，给出十六倍的容量。 -/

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

theorem joint_faces (w : Completion.scene G s v Y fs) (ts : List (Face V)) :
    joint l (ts.flatMap sides) (fs.flatMap sides) = constantWeight l ts Y := by
  have t (p : V → Bool) : kernel (fs.flatMap sides) p ↔ plain (trace Y p) :=
    TopLayer.constant w p
  apply SignedSum.change
  intro p _
  simp only [t,mark]
  split <;> split <;> split <;> simp_all

theorem zero_kernel (p : V → Bool) : kernel [] p := fun _ => rfl

theorem empty_tied : tied [] x y ↔ x = y := by
  refine ⟨fun h => ?_,fun t _ _ => congrArg _ t⟩
  have k := h (fun i => decide (i=y)) (zero_kernel _)
  simpa using k

theorem rank_empty (w : Completion.scene G s v Y fs) : degrees [] Y = 4 := by
  have t (i j : Seat) : tied [] (Y i) (Y j) ↔ i = j :=
    empty_tied.trans (CutPath.rim_inj w.wheel).eq_iff
  simp [degrees,RimRank.rest,RimRank.rank,RimRank.seen,t]

theorem sixteen (w : Completion.scene G s v Y fs) :
    2 ^ (s.erase v).length = 16 * size (s.erase v) (fs.flatMap sides) := by
  let l := s.erase v
  have k : weight l [] = 2 ^ l.length := by
    have m (p : V → Bool) : mark (kernel [] p) = 1 := by simp [mark,zero_kernel]
    simp only [weight,size,List.flatMap_nil,m]
    exact Alternating.constant _ (w.supp.1.erase _)
  have a := RimRank.exact (ts := []) w (List.nil_sublist fs)
  have h : joint l (List.flatMap sides []) (fs.flatMap sides) = size l (fs.flatMap sides) := by
    simp [joint,zero_kernel,size]
  rw [← joint_faces w,h,k,List.flatMap_nil,rank_empty w] at a
  exact a

theorem separated (w : Completion.scene G s v Y fs) (d : divide fs ts us) :
    paired (s.erase v) (ts.flatMap sides) (us.flatMap sides) (fs.flatMap sides) := by
  intro p _ r q _ k
  unfold form phase
  rw [ComplementRim.collapse w,ComplementRim.orthogonal w d r k,ite_eq_left rfl]

end Xinghan.Joint.RimSpace
