import FourteenCrossBalanceAlone

/-! 内点的异同完全固定以后，四项已经平衡。无需比较不同截面的基数。 -/

namespace Xinghan.Joint.CrossBalance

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

theorem per_mask (n : Supports (cut G v) l) (w : Wheel G v Y)
    (a : shift ρ τ = mask) (r : V → Bool) :
    bucket (cut G v) l Y ρ τ r +
      bucket (cut G v) l Y (turn .p (turn .t ρ)) (turn .p (turn .t τ)) r =
    bucket (cut G v) l Y (turn .p ρ) (turn .p τ) r +
      bucket (cut G v) l Y (turn .t ρ) (turn .t τ) r := by
  by_cases h : trace Y r = mask
  · rcases alone w h with u|u
    · have e := TwinField.amount n (n.2 _ _ (w.edge .p)).1 u
      rw [e,e]
    have e := TwinField.amount n (n.2 _ _ (w.edge .t)).1 u
    rw [commute,commute τ,e,e,Int.add_comm]
  have z (ρ τ : Seat → Bool) (k : shift ρ τ = mask) :
      bucket (cut G v) l Y ρ τ r = 0 :=
    TwinField.mismatch (fun b => h (b.trans k)) _ _
  rw [z _ _ a,z _ _ (by rw [unchanged,unchanged,a]),
    z _ _ (by rw [unchanged,a]),z _ _ (by rw [unchanged,a])]

theorem four_terms (n : Supports (cut G v) l) (w : Wheel G v Y)
    (a : shift ρ τ = mask) :
    total (cut G v) l Y ρ * total (cut G v) l Y τ +
      total (cut G v) l Y (turn .p (turn .t ρ)) * total (cut G v) l Y (turn .p (turn .t τ)) =
    total (cut G v) l Y (turn .p ρ) * total (cut G v) l Y (turn .p τ) +
      total (cut G v) l Y (turn .t ρ) * total (cut G v) l Y (turn .t τ) := by
  simp only [TwinField.product _ n.1,acc]
  rw [← sum_add,← sum_add]
  exact congrArg List.sum (List.map_congr_left (fun r _ => per_mask n w a r))

end Xinghan.Joint.CrossBalance
