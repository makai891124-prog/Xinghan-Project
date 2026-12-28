import FourteenWeakBoundarySource

/-! 两份相邻起点的报告，一份在末两席读一，另一份在首尾读一。分歧区若接通两端，重合区就不能穿过。 -/

namespace Xinghan.Joint.WeakBoundary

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

theorem readings (a : pairAt G Y p) (b : pairAt G (pos Y .q) q) :
    part p q true (Y .p) ∧ part p q false (Y .q) ∧ part p q false (Y .r) ∧
      part p q true (Y .s) ∧ part p q false (Y .t) := by
  obtain ⟨_,g,h,k,m,n⟩ := a
  obtain ⟨_,e,f,i,j,l⟩ := b
  simp only [pos,atSeat,next] at e f i j l
  simp [part,g,h,k,m,n,e,f,i,j,l]

theorem cannot (w : Wheel G v Y)
    (k : region (cut G v) p q true (Y .p) (Y .s)) :
    ¬region (cut G v) p q false (Y .t) (Y .q) := by
  intro h
  refine LiftWalk.rim_separate w ⟨_,_,k,reverse_walk h,?_⟩
  intro x a b
  rw [part] at a b
  rw [a] at b
  contradiction

theorem first_region (a : pairAt G Y p) (b : pairAt G (pos Y .q) q)
    (h : ¬region G p q true (Y .p) (Y .s)) :
    ∀ i, region G p q true (Y .p) (Y i) ↔ i = .p := by
  obtain ⟨e,f,g,_,k⟩ := readings a b
  have r (x) (t : part p q false x) : ¬region G p q true (Y .p) x :=
    AgreeSwitch.outside fun m => Bool.false_ne_true (t.symm.trans m)
  intro i
  cases i <;> simp [AgreeSwitch.both e,r _ f,r _ g,h,r _ k]

theorem last_region (w : Wheel G v Y) (a : pairAt (cut G v) Y p)
    (b : pairAt (cut G v) (pos Y .q) q)
    (h : region (cut G v) p q true (Y .p) (Y .s)) :
    ∀ i, region (cut G v) p q false (Y .t) (Y i) ↔ i = .t := by
  obtain ⟨e,f,_,j,k⟩ := readings a b
  have r (x) (t : part p q true x) : ¬region (cut G v) p q false (Y .t) x :=
    AgreeSwitch.outside fun m => Bool.false_ne_true (m.symm.trans t)
  have g : ¬region (cut G v) p q false (Y .t) (Y .r) :=
    fun m => cannot w h (AgreeSwitch.extend m ((cut G v).symm (w.edge .q)) f)
  intro i
  cases i <;> simp [r _ e,cannot w h,g,r _ j,AgreeSwitch.both k]

end Xinghan.Joint.WeakBoundary
