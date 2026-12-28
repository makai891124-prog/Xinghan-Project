import FourteenInnerCountTable

/-! 只按角路径计数，证明五处全同的核重等于内部角簇数加一对应的二的幂。 -/

namespace Xinghan.Joint.InnerCount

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

theorem outer_value (M : Weave Bool V fs D) (h : represents G Y M p)
    (a : plain (trace Y p)) (i : Slot V) (b : visible Y (classes fs D) (value (classes fs D) i)) :
    value M i = p (Y .p) := by
  obtain ⟨j,k⟩ := b
  have t : joined fs D i (Slot.base (Y j)) := CornerPath.equivalent.mp k
  exact (CornerPath.constant M t).trans ((h.1 j).symm.trans (a j))

theorem collapses (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) :
    realizesAll G Y (merge Y (classes fs D)) (fun p => kernel D p ∧ plain (trace Y p)) := by
  refine ⟨fun _ t => t.1,?_,?_⟩
  · intro k p m t
    refine ⟨m,fun i => ?_⟩
    have h (j) : p (Y j) = k ((classes fs D).base (Y .p)) := by
      rw [t.1]
      change k ((merge Y (classes fs D)).base (Y j)) = _
      rw [uniform]
    exact (h i).trans (h _).symm
  intro p M t h i j e
  rw [at_value,at_value,equal] at e
  rcases e with b|⟨b,c⟩
  · exact CornerPath.constant M (CornerPath.equivalent.mp b)
  exact (outer_value M h t.2 i b).trans (outer_value M h t.2 j c).symm

noncomputable def inner (fs : List (Face V)) (E D : List (Edge V)) (Y : Seat → V) :=
  (hidden E Y (classes fs D)).length

theorem natural (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D) :
    acc (switchCube (s.erase v)) (fun p => mark (kernel D p ∧ plain (trace Y p))) =
      2 ^ (inner fs E D Y + 1) := by
  rw [AngleCount.count _ w j d u c (collapses _ _ _ _),length _ w j]
  rfl

end Xinghan.Joint.InnerCount
