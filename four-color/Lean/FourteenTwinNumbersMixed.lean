import FourteenTwinNumbersPair

/-! 同一异同表，再换一组起始读数，得到另一条乘积恒等式。 -/

namespace Xinghan.Joint.TwinNumbers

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

open AngleCount (Tag labels coarser realizesAll totalClasses)
open CornerPath (surface)
variable {α β : Tag V}

open InnerCount (loops)
open MarkedFaces (localWeight mass block)
variable {ts₀ : List (Face V)}

open MixedFaces (mixed varies retained amount)
variable {C : Weave Λ V fs D}

open Xinghan.Fixed (Wheel Good)
open Chambers (tri)
variable {i₁' i₂' i₃' : Seat}
variable {P₁ : V → Prop} {ε : Bool} {α₁ β₁ : V → Color}

open AgreeSwitch (admissible part region flipAt)
variable {I₁ : Seat → V}

open WeakBoundary (pairAt)
open Xinghan.Fixed (cube_nodup)
variable {ω : (V → Bool) × (V → Bool)} {R₀ : V → Bool}
  {α₂ β₂ : Bool}

open TwinField (patch total bucket turn accepts)
variable {p₁ q₁ : Seat → Bool}

open SingleSeat (atOne)

theorem mixed_formula (n : Supports (cut G v) l) (w : Wheel G v Y) :
    let a := A (cut G v) l Y
    let d := Dn (cut G v) l Y
    let b := S (cut G v) l Y
    a .p * d .r + d .p * b .r = b .q * d .s + a .r * d .q := by
  have m : shift (beside .p) (beyond .r) = CrossBalance.mask := by
    funext i
    cases i <;> simp [shift,beside,beyond,atSeat,atOne,next,CrossBalance.mask]
  have h := CrossBalance.four_terms n w m
  have i : turn .p (turn .t (beside .p)) = beyond .p := by
    funext j
    cases j <;> simp [turn,flipAt,beside,beyond,atOne,atSeat,next]
  have j : turn .p (turn .t (beyond .r)) = fun j => !atOne .r j := by
    funext j
    cases j <;> simp [turn,flipAt,beyond,atSeat,atOne,next]
  have k : turn .p (beside .p) = atOne .q := by
    funext j
    cases j <;> simp [turn,flipAt,beside,atOne,next]
  have b : turn .p (beyond .r) = fun j => !beyond .s j := by
    funext j
    cases j <;> simp [turn,flipAt,beyond,atSeat,atOne,next]
  have c : turn .t (beside .p) = fun j => !beside .r j := by
    funext j
    cases j <;> simp [turn,flipAt,beside,atOne,next]
  have d : turn .t (beyond .r) = fun j => !beyond .q j := by
    funext j
    cases j <;> simp [turn,flipAt,beyond,atSeat,atOne,next]
  rw [i,j,k,b,c,d,equal n w (atOne .r),equal n w (beyond .s),equal n w (beside .r),
    equal n w (beyond .q)] at h
  exact h

end Xinghan.Joint.TwinNumbers
