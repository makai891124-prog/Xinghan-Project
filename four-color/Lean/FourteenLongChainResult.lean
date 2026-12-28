import FourteenLongChainRotate

/-! 把开放五帧接回真正的五邻点问题。任取一个合法开头，无双重复用时都能走到另一份相同边界的内部报告。 -/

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

theorem build (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (u : trace Y p = beyond .p) (k : trace Y r = beyond .r)
    (a : compatible (cut G v) p r) :
    ∃ t₀ q t, chain (cut G v) Y p r t₀ q t := by
  obtain ⟨e,g,i⟩ := onward w d a u k
  obtain ⟨q,h,j⟩ := onward w d i k g
  obtain ⟨t,l,m⟩ := onward w d j g h
  exact ⟨e,q,t,u,k,g,h,l,a,i,reverse j,m⟩

theorem next_start (w : Wheel G v Y) (d : ¬DoubleUse G v) (a : chain (cut G v) Y p r t₀ q t) :
    ∃ p', trace Y p' = beyond .p ∧ compatible (cut G v) p' t := by
  obtain ⟨p',u,k⟩ := onward w d a.de a.d a.e
  exact ⟨p',u,reverse k⟩

theorem two_possible (g : sheet G v Y fs) (d : ¬DoubleUse G v)
    (u : trace Y p = beyond .p) (k : trace Y r = beyond .r)
    (a : compatible (cut G v) p r) :
    ∃ t p', trace Y p' = beyond .p ∧ trace Y t = beyond .s ∧
      compatible (cut G v) p' t ∧ ¬compatible (cut G v) p t ∧ p' ≠ p := by
  obtain ⟨e,q,t,m⟩ := build g.wheel d u k a
  obtain ⟨p',x,y⟩ := next_start g.wheel d m
  have b := SquareTurn.five_open g.shortest.1 m.a m.d m.b m.e m.c m.ab m.bc m.dc m.de
  exact ⟨t,p',x,m.e,y,b,fun j => b (j ▸ y)⟩

theorem required (w : Completion.scene G s v Y fs) (d : ¬DoubleUse G v) :
    ∃ p r t₀ q t, chain (cut G v) Y p r t₀ q t ∧
      2 ≤ MirrorFace.mass fs (TetherArea.anchored (cut G v) Y p r t₀ q t) := by
  obtain ⟨p,r,u,k,a⟩ := source w
  obtain ⟨e,q,t,m⟩ := build w.wheel d u k a
  exact ⟨p,r,e,q,t,m,TetherArea.two (StripFlow.underlying w) m⟩

end Xinghan.Joint.LongChain
