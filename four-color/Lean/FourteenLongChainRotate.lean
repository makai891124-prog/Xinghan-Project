import FourteenLongChainAdvance

/-! 旋转起点并接合任意相容的两份报告。没有双重复用时，能继续走任意多步。 -/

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

def leap (i : Seat) := next (next i)

theorem recover (o : Seat) :
    trace (pos Y o) p = beyond i₁ ↔ trace Y p = beyond (atSeat o i₁) := by
  have v (i j : Seat) : atSeat o i = atSeat o j ↔ i = j :=
    ⟨fun k => (Xinghan.Shadow.undo o i).symm.trans
      ((congrArg (atSeat (Xinghan.Shadow.back o)) k).trans (Xinghan.Shadow.undo o j)),
      fun k => congrArg _ k⟩
  have u (i j : Seat) : beyond (atSeat o j) (atSeat o i) = beyond j i := by
    have b : next (atSeat o j) = atSeat o (next j) := Xinghan.Shadow.reindex o j .q
    rw [TwinNumbers.beyond,TwinNumbers.beyond,Xinghan.Shadow.reindex,b]
    simp [SingleSeat.atOne,v]
  constructor
  · intro k
    funext i
    rw [← Xinghan.Shadow.redo o i,u]
    exact congrFun k _
  intro k
  funext i
  exact (congrFun k (atSeat o i)).trans (u i i₁)

theorem onward (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : compatible (cut G v) p q) (e : trace Y p = beyond i₁)
    (h : trace Y q = beyond (leap i₁)) :
    ∃ r, trace Y r = beyond (leap (leap i₁)) ∧ compatible (cut G v) q r := by
  let o := next (leap i₁)
  have b : atSeat o .t = leap i₁ := Xinghan.Shadow.cycle _
  have c : atSeat o .r = i₁ := by cases i₁ <;> rfl
  have k : atSeat o .q = leap (leap i₁) := rfl
  obtain ⟨r,u,m⟩ := advance (w.view o) d (reverse a) ((recover o).mpr (by rw [b,h]))
    ((recover o).mpr (by rw [c,e]))
  exact ⟨r,k ▸ ((recover o).mp u),m⟩

end Xinghan.Joint.LongChain
