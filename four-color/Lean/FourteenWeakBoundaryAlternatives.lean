import FourteenWeakBoundaryPaths

/-! 若末席能成为少数就留下它。否则同一片手术给出左右两席分别成为少数的两份报告。 -/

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

theorem left (a : pairAt G Y p) (b : pairAt G (pos Y .q) q)
    (h : ¬region G p q true (Y .p) (Y .s)) : available G Y .t := by
  have t := first_region a b h
  refine ⟨_,(AgreeSwitch.together a.1 b.1 true (Y .p)).2,?_⟩
  obtain ⟨_,e,f,i,j,l⟩ := b
  simp only [pos,atSeat,next] at e f i j l
  intro k
  simp only [flipAt,t]
  cases k <;> simp [SingleSeat.atOne,e,f,i,j,l]

theorem right (w : Wheel G v Y) (a : pairAt (cut G v) Y p)
    (b : pairAt (cut G v) (pos Y .q) q)
    (h : region (cut G v) p q true (Y .p) (Y .s)) :
    available (cut G v) Y .s ∧ available (cut G v) Y .p := by
  have t := last_region w a b h
  have u := AgreeSwitch.together a.1 b.1 false (Y .t)
  refine ⟨⟨_,u.1,?_⟩,⟨_,u.2,?_⟩⟩
  · obtain ⟨_,e,f,i,j,l⟩ := a
    intro k
    simp only [flipAt,t]
    cases k <;> simp [SingleSeat.atOne,e,f,i,j,l]
  obtain ⟨_,e,f,i,j,l⟩ := b
  simp only [pos,atSeat,next] at e f i j l
  intro k
  simp only [flipAt,t]
  cases k <;> simp [SingleSeat.atOne,e,f,i,j,l]

theorem local_pair (w : Wheel G v Y) (a : pairAt (cut G v) Y p)
    (b : pairAt (cut G v) (pos Y .q) q) :
    available (cut G v) Y .t ∨
      (available (cut G v) Y .s ∧ available (cut G v) Y .p) := by
  by_cases h : region (cut G v) p q true (Y .p) (Y .s)
  · exact .inr (right w a b h)
  exact .inl (left a b h)

theorem every (w : Completion.scene G s v Y fs) (o : Seat) :
    available (cut G v) Y o ∨
      (available (cut G v) Y (atSeat o .t) ∧ available (cut G v) Y (next o)) := by
  obtain ⟨p,a⟩ := source w (next o)
  obtain ⟨q,b⟩ := source w (next (next o))
  rw [← shifted (Y := Y) (o := next o)] at b
  have k := local_pair (w.wheel.view _) a b
  rw [move,move,move] at k
  have m : atSeat (next o) .t = o := Xinghan.Shadow.cycle o
  rw [m] at k
  exact k

end Xinghan.Joint.WeakBoundary
