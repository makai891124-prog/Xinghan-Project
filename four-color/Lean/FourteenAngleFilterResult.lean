import FourteenAngleFilterRead

/-! 只求和那些外圈四比一并且每张面都非全同的角标价。该式不需要预先列举顶点场。 -/

namespace Xinghan.Joint.AngleFilter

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

noncomputable def signed (G : Graph V) (v : V) (l : List V) (fs : List (Face V)) (Y : Seat → V) :=
  acc (parts fs) (fun ts => (-1 : Int)^ts.length *
    choices fs (AdjacencySum.edges (cut G v) l) (surface G v l (ts.flatMap sides)) Y)

theorem exact (w : Completion.scene G s v Y fs) :
    signed G v (s.erase v) fs Y = 2 * PurePaths.balance G v (s.erase v) fs Y := by
  rw [← PurePaths.exact w,MixedFaces.kept w,signed]
  apply SignedSum.change
  intro ts m
  rw [all w (SignedSum.selected.mp m)]

theorem disk (w : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ 0 < signed G v (s.erase v) fs Y := by
  rw [PurePaths.disk w,exact w]
  omega

def target := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → 0 < signed G v (s.erase v) fs Y

theorem four_iff : FourColor ↔ target := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs w => (disk w).mp (h V G s v Y fs w),
    fun h V G s v Y fs w => (disk w).mpr (h V G s v Y fs w)⟩

end Xinghan.Joint.AngleFilter
