import FourteenAngleCountLabels

/-! 若目标角标价在标签的每一簇内恒同，就能给实际出现的每簇恰好指定一位，保持同一份顶点报告。 -/

namespace Xinghan.Joint.AngleCount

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

def coarser (C : Weave Λ V fs D) (M : Weave Bool V fs D) :=
  ∀ i k, value C i = value C k → value M i = value M k

noncomputable def code (C : Weave Λ V fs D) (M : Weave Bool V fs D) (z : Λ) :=
  decide (∃ i, value C i = z ∧ value M i = true)

theorem recode {C : Weave Λ V fs D} (h : coarser C M) (i : Slot V) :
    code C M (value C i) = value M i := by
  apply Bool.eq_iff_iff.mpr
  rw [code,decide_eq_true_iff]
  constructor
  · rintro ⟨k,a,b⟩
    exact (h i k a.symm).trans b
  exact fun t => ⟨i,rfl,t⟩

theorem represent {C : Weave Λ V fs D} (w : Completion.scene G s v Y fs)
    (j : presents (cut G v) E) (h : coarser C M)
    (a : represents (cut G v) Y M p) :
    ∃ k ∈ switchCube (labels E C), represents (cut G v) Y (readAs C k) p := by
  obtain ⟨k,m,t⟩ := cube_matches (labels E C) (code C M)
  refine ⟨k,m,?_,?_⟩
  · intro i
    change p (Y i) = k (C.base (Y i))
    rw [t _ (outer C w j i),a.1]
    exact (recode h (Slot.base _)).symm
  intro x y e
  obtain ⟨l,r⟩ := present C j e
  change (p x ^^ p y) = (k (C.first x y) ^^ k (C.last x y))
  rw [a.2 x y e,t _ l,t _ r]
  have b : code C M (C.first x y) = M.first x y := recode h (first _ _)
  have c : code C M (C.last x y) = M.last x y := recode h (last _ _)
  rw [b,c]

def realizesAll (G : Graph V) (Y : Seat → V) (C : Weave Λ V fs D)
    (P : (V → Bool) → Prop) :=
  (∀ p, P p → kernel D p) ∧
  (∀ k p, kernel D p → represents G Y (readAs C k) p → P p) ∧
  ∀ p M, P p → represents G Y M p → coarser C M

end Xinghan.Joint.AngleCount
