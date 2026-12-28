import FourteenLongChainStep

/-! 固定一份隔位报告。有前一份搭档却无双重复用时，一定能找到后一份搭档。 -/

namespace Xinghan.Joint.LongChain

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

open TwinNumbers (beside beyond)
open StripFlow (sheet)
variable {φ₁ φ₂ : Seat → V → Bool}
  {b₁' b₂' b₃' b₄' b₅' : Bool}

open SquareTurn (clean compatible combine line readOne apart)
variable {F₂ : V → V → V → Int} {F₃ : V → V → V → Prop}

open MirrorFace (chain mirror score)
variable {J K' : V → Int} {Q R' : V → Prop}

variable {P₂ : V → Prop}

theorem exit (w : Wheel G v Y) (a : compatible (cut G v) p q)
    (u : trace Y p = beyond .t) (b : trace Y q = turn .p (beyond .r)) :
    DoubleUse G v := by
  have i := CutPath.rim_inj w
  refine ⟨_,Y .p,Y .s,Y .r,Y .t,read a,w.spoke _,w.spoke _,w.spoke _,w.spoke _,
    fun h => Seat.noConfusion (i h),fun h => Seat.noConfusion (i h),
    fun h => Seat.noConfusion (i h),fun h => Seat.noConfusion (i h),?_,?_⟩
  · apply Prod.ext
    · exact (congrFun u .p).trans (congrFun u .s).symm
    change q (Y .p) = q (Y .s)
    rw [show q (Y .p) = _ from congrFun b .p,show q (Y .s) = _ from congrFun b .s]
    simp [turn,flipAt,TwinNumbers.beyond,atSeat,next,SingleSeat.atOne]
  apply Prod.ext
  · exact (congrFun u .r).trans (congrFun u .t).symm
  change q (Y .r) = q (Y .t)
  rw [show q (Y .r) = _ from congrFun b .r,show q (Y .t) = _ from congrFun b .t]
  simp [turn,flipAt,TwinNumbers.beyond,atSeat,next,SingleSeat.atOne]

theorem forced (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : compatible (cut G v) p q)
    (u : trace Y p = beyond .t) (b : trace Y q = beyond .r) :
    (∀ j, patch (cut G v) p false (Y .t) (Y j) ↔ j = .t) := by
  have k : beyond .t = CrossBalance.mask := by funext i; cases i <;> rfl
  rcases CrossBalance.alone w (u.trans k) with g|g
  · exact False.elim (d (exit w (change a (Y .p) true) u (by rw [TwinField.trace_flip g,b])))
  exact g

theorem advance (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : compatible (cut G v) p q)
    (u : trace Y p = beyond .t) (b : trace Y q = beyond .r) :
    ∃ t, trace Y t = beyond .q ∧ compatible (cut G v) p t := by
  have k := forced w d a u b
  refine ⟨_,?_,invert (change a (Y .t) false)⟩
  have i := (TwinField.trace_flip k q).trans (congrArg (turn .t) b)
  funext j
  change (!(trace Y (flipAt (patch (cut G v) p false (Y .t)) q) j)) = _
  rw [i]
  cases j <;> simp [turn,flipAt,TwinNumbers.beyond,atSeat,next,SingleSeat.atOne]

end Xinghan.Joint.LongChain
