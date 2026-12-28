import FourteenAngleCountResult

/-! 把接触外侧的所有角簇接到同一参考标签上。其余标签全部保留，不必提前知道会有多少内部回路。 -/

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

def visible (Y : Seat → V) (C : Weave Λ V fs D) (a : Λ) :=
  ∃ i, a = C.base (Y i)

noncomputable def unify (Y : Seat → V) (C : Weave Λ V fs D) (a : Λ) :=
  if visible Y C a then C.base (Y .p) else a

noncomputable def merge (Y : Seat → V) (C : Weave Λ V fs D) : Weave Λ V fs D where
  base x := unify Y C (C.base x)
  first x y := unify Y C (C.first x y)
  last x y := unify Y C (C.last x y)
  corner _ _ _ f := congrArg _ (C.corner _ _ _ f)
  outside _ _ f := ⟨congrArg _ (C.outside _ _ f).1,congrArg _ (C.outside _ _ f).2⟩
  cross _ _ f := ⟨congrArg _ (C.cross _ _ f).1,congrArg _ (C.cross _ _ f).2⟩
  stay _ _ f := ⟨congrArg _ (C.stay _ _ f).1,congrArg _ (C.stay _ _ f).2⟩

theorem at_value (C : Weave Λ V fs D) (Y : Seat → V) (i : Slot V) :
    value (merge Y C) i = unify Y C (value C i) := by cases i <;> rfl

theorem seen (C : Weave Λ V fs D) (Y : Seat → V) (i : Seat) :
    visible Y C (C.base (Y i)) := ⟨i,rfl⟩

theorem uniform (C : Weave Λ V fs D) (Y : Seat → V) (i : Seat) :
    (merge Y C).base (Y i) = C.base (Y .p) := ite_eq_left (seen C Y i)

theorem equal (Y : Seat → V) (C : Weave Λ V fs D) {a b : Λ} :
    unify Y C a = unify Y C b ↔ a = b ∨ (visible Y C a ∧ visible Y C b) := by
  have t := seen C Y .p
  unfold unify
  split <;> split <;> grind only

end Xinghan.Joint.InnerCount
