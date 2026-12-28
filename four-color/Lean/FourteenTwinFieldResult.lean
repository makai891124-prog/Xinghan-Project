import FourteenTwinFieldPatch

/-! 若一簇在外圈只触一处，这一处在两份报告中同时取反，差值分组的基数严格不变。 -/

namespace Xinghan.Joint.TwinField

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

noncomputable def turn (a : Seat) (ρ : Seat → Bool) := flipAt (fun i => i = a) ρ

theorem trace_flip (a : ∀ i, P₁ (Y i) ↔ i = i₁) (p : V → Bool) :
    trace Y (flipAt P₁ p) = turn i₁ (trace Y p) := by
  funext i
  simp only [trace,turn,flipAt,a]
  split <;> simp_all

theorem trace_iff (a : ∀ i, P₁ (Y i) ↔ i = i₁) (p : V → Bool) (ρ : Seat → Bool) :
    trace Y (flipAt P₁ p) = turn i₁ ρ ↔ trace Y p = ρ := by
  rw [trace_flip a]
  constructor
  · intro k
    have h := congrArg (turn i₁) k
    simpa only [turn,AgreeSwitch.twice] using h
  exact congrArg _

theorem regroup (G : Graph V) (Y : Seat → V) (ρ τ : Seat → Bool) (p r : V → Bool) :
    (accepts G Y ρ p ∧ accepts G Y τ (shift p r)) ↔
    across G r p ∧ trace Y p = ρ ∧ trace Y (shift p r) = τ :=
  ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem amount (n : Supports G l) (i : u ∈ l)
    (a : ∀ j, patch G r ε u (Y j) ↔ j = i₁) (ρ τ : Seat → Bool) :
    bucket G l Y (turn i₁ ρ) (turn i₁ τ) r = bucket G l Y ρ τ r := by
  unfold bucket
  rw [← IndependentFields.reindex (cube_nodup n.1) (AgreeSwitch.twice (patch G r ε u))
      (fun _ => preserve n i)]
  refine change fun p _ => ?_
  simp only [regroup]
  simp only [inverse,pair_flip,trace_iff a]

end Xinghan.Joint.TwinField
