import FourteenTopLayerResult

/-! 任意给角标签重新定价。沿边的差模二积成顶点势，守恒保证这个势仍在原核里。 -/

namespace Xinghan.Joint.OuterKernel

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

theorem recover (a : inside s D) (nd : s.Nodup) (c : closed D)
    (h : ∀ x y, (x,y) ∈ D → W x y % 2 = diff p x y % 2)
    (b : ∀ t : V → Int, total D (fun x y => W x y * (t x + t y)) = 0) :
    kernel D p := by
  apply (Alternating.iff_kernel a nd p).mpr
  intro q _
  have r := Cancellation.pair a nd c (fun x => p x && q x)
  let U := fun x y => atEnd (opposite p) q x y + atEnd ones (fun z => p z && q z) x y
  have g : total D U % 2 = 0 := by
    have j := b (fun x => one (q x))
    refine Eq.trans (ParityMarks.total_mod (U := fun x y =>
      W x y * (one (q x) + one (q y))) ?_) (by rw [j]; rfl)
    intro x y i
    rw [Int.mul_emod (W x y),h x y i,← Int.mul_emod]
    simp only [U,DiskDual.diff,atEnd,opposite,ones,DiskDual.pair_bit,Int.mul_one,Int.sub_mul,Int.mul_add]
    rw [Int.mul_comm (one (q x)),Int.mul_comm (one (q y))]
    omega
  unfold U at g
  rw [total_add] at g
  unfold form phase
  rw [ite_eq_left (by omega)]

theorem integrate (M : Weave R V fs D) (g : R → Int)
    (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) :
    ∃ p, kernel D p ∧ ∀ x y, (cut G v).edge x y → along M g x y % 2 = diff p x y % 2 := by
  obtain ⟨p,h⟩ := DiskDual.flat_bit (StripFlow.underlying w) (CornerSum.skew M g) (CornerSum.flat M g)
  have k : ∀ x y, (x,y) ∈ D → (cut G v).edge x y :=
    fun x y i => (j x y).mp (.inl (u.subset i))
  have a : inside s D := fun x y i => w.supp.2 x y (k x y i).1
  exact ⟨p,recover a w.supp.1 c (fun x y i => h x y (k x y i))
    (CornerSum.conserved M g w j d u),h⟩

end Xinghan.Joint.OuterKernel
