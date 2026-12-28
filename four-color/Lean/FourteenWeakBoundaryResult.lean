import FourteenWeakBoundaryAlternatives

/-! 五条相邻关系中，每一条至少有一端可独自读一，所有三角形同时出现两种值。所以至少有三个这样的位置。 -/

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

noncomputable def count (G : Graph V) (Y : Seat → V) :=
  five (fun i => mark (available G Y i))

theorem adjacent (w : Completion.scene G s v Y fs) (i : Seat) :
    available (cut G v) Y i ∨ available (cut G v) Y (next i) :=
  (every w i).imp_right And.right

theorem pair_bound (w : Completion.scene G s v Y fs) (i : Seat) :
    1 ≤ mark (available (cut G v) Y i) + mark (available (cut G v) Y (next i)) := by
  rcases adjacent w i with h|h <;> simp only [mark,h,ite_true] <;> split <;> omega

theorem three (w : Completion.scene G s v Y fs) : 3 ≤ count (cut G v) Y := by
  have a := pair_bound w .p
  have b := pair_bound w .q
  have c := pair_bound w .r
  have d := pair_bound w .s
  have e := pair_bound w .t
  simp only [next] at a b c d e
  simp only [count,five]
  omega

theorem retained (w : Completion.scene G s v Y fs) (i : Seat)
    (b : available (cut G v) Y i) :
    ∃ p, MixedFaces.retained fs Y p ∧ admissible (cut G v) p ∧
      ∀ j, p (Y j) = SingleSeat.atOne i j := by
  obtain ⟨p,k,t⟩ := b
  refine ⟨p,⟨?_,?_⟩,k,t⟩
  · simp only [level,five,t]
    cases i <;> simp [SingleSeat.atOne,FiveMoment.spin]
  rintro ⟨x,y,z⟩ m
  exact k x y z (FiveProbes.triangle w (.inl (.inl m)))

end Xinghan.Joint.WeakBoundary
