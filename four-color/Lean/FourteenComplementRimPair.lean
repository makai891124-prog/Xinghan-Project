import FourteenBoundaryMassResult

/-! 两批互补面的核向量放在一起，内部贡献消去，留下五个边界点上的交替双线性式。 -/

namespace Xinghan.Joint.ComplementRim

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

noncomputable def pair (ρ τ : Seat → Bool) :=
  five fun i => one (τ i) * one (ρ (next i)) + one (τ (next i)) * one (ρ i)

theorem collapse (w : Completion.scene G s v Y fs) (p q : V → Bool) :
    total (fs.flatMap sides) (atEnd (SignedSum.opposite p) q) % 2 =
      pair (trace Y p) (trace Y q) % 2 := by
  obtain ⟨D,h⟩ := w.shortest.1.2
  let T := atEnd (SignedSum.opposite p) q
  have r : total (D.map Prod.swap) T = total D T := by
    rw [Area.reversed]
    exact total_on fun _ _ _ => Int.add_comm _ _
  have k : total (border Y) T = pair (trace Y p) (trace Y q) := by
    simp only [T,total,border,pair,five,trace,next,List.map_cons,List.sum_cons,List.sum_nil,
      List.map_nil,atEnd,SignedSum.opposite]
    omega
  change total (fs.flatMap sides) T % 2 = _
  rw [Surgery.perm_total h,total_append,total_append,r,k]
  omega

theorem orthogonal (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (a : kernel (ts.flatMap sides) p) (b : kernel (us.flatMap sides) q) :
    pair (trace Y p) (trace Y q) % 2 = 0 := by
  have nd := w.supp.1.erase v
  have t := Cancellation.pair (BoundaryParity.supports w (left_sub d)) nd a q
  have r := Cancellation.pair (BoundaryParity.supports w (left_sub (BoundaryMass.symm d))) nd b p
  have k : total (us.flatMap sides) (atEnd (SignedSum.opposite p) q) =
      total (us.flatMap sides) (atEnd (SignedSum.opposite q) p) := by
    apply total_on
    intro x y _
    simp only [atEnd,SignedSum.opposite]
    grind only
  rw [← collapse w,BoundaryMass.add d,k]
  omega

theorem on_classes (w : Completion.scene G s v Y fs) (d : divide fs ts us)
    (a : compatible (ts.flatMap sides) Y ρ) (b : compatible (us.flatMap sides) Y τ) :
    pair ρ τ % 2 = 0 := by
  obtain ⟨p,_,k,rfl⟩ := (OuterKernel.faces w (left_sub d) _).mp a
  obtain ⟨q,_,r,rfl⟩ := (OuterKernel.faces w (left_sub (BoundaryMass.symm d)) _).mp b
  exact orthogonal w d k r

end Xinghan.Joint.ComplementRim
