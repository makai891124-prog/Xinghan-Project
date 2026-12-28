import FourteenSingleSeatSeat

/-! 单独成簇的位置各给出同样多的内部实现。翻转一份核向量建立等势，未单独成簇时一份都没有。 -/

namespace Xinghan.Joint.SingleSeat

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

noncomputable def weightAt (l : List V) (ts : List (Face V)) (Y : Seat → V) (o : Seat) :=
  localWeight l ts (fun p => mark (alone o (trace Y p)))

noncomputable def constantWeight (l : List V) (ts : List (Face V)) (Y : Seat → V) :=
  localWeight l ts (fun p => mark (plain (trace Y p)))

theorem shift_at (t : trace Y p = atOne o) (q : V → Bool) :
    alone o (trace Y (shift p q)) ↔ plain (trace Y q) := by
  have h : trace Y (shift p q) = fun j => trace Y q j ^^ atOne o j :=
    funext fun j => congrArg (fun b => trace Y q j ^^ b) (congrFun t j)
  rw [h,change]

theorem unit (nd : l.Nodup) (f : full l (ts.flatMap sides) Y) (o : Seat) :
    weightAt l ts Y o =
      mark (single (ts.flatMap sides) Y o) * constantWeight l ts Y := by
  by_cases k : single (ts.flatMap sides) Y o
  · obtain ⟨p,m,h,t⟩ := (available f).mp k
    unfold weightAt constantWeight localWeight
    rw [← translate nd m]
    simp only [shift_at t,Probes.shift_kernel h]
    simp [mark,k]
  rw [show mark (single (ts.flatMap sides) Y o) = 0 by simp [mark,k],Int.zero_mul]
  apply SignedSum.zero
  intro p _
  by_cases h : kernel (ts.flatMap sides) p
  · have r : ¬ alone o (trace Y p) := fun i => k (necessary h i)
    simp [mark,r]
  simp [mark,h]

theorem positive (l : List V) (ts : List (Face V)) (Y : Seat → V) :
    0 < constantWeight l ts Y := by
  have z : kernel (ts.flatMap sides) (fun _ => false) := by
    intro x
    simp [row,SignedSum.opposite,one,total_zero]
  have h : plain (trace Y (fun _ => false)) := fun _ => rfl
  have n (p : V → Bool) (_ : p ∈ switchCube l) :
      0 ≤ mark (plain (trace Y p)) * mark (kernel (ts.flatMap sides) p) :=
    Int.mul_nonneg (marked _) (marked _)
  refine (SignedSum.positive n).mpr ⟨fun _ => false,?_,by simp [mark,z,h]⟩
  exact member.mpr fun _ _ => rfl

end Xinghan.Joint.SingleSeat
