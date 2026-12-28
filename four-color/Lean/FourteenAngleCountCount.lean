import FourteenAngleFieldResult

/-! 对一个有限出现表取不同的标签。标签自身只需能判等，不必预设全体标签有穷。 -/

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

noncomputable def uniqueList {α : Type} : List α → List α
  | [] => []
  | x::l => if x ∈ uniqueList l then uniqueList l else x :: uniqueList l

theorem inside_list : a₁ ∈ uniqueList K ↔ a₁ ∈ K := by
  induction K with
  | nil => simp [uniqueList]
  | cons x l ih =>
    rw [uniqueList,List.mem_cons]
    split
    · rename_i h
      refine ⟨fun t => .inr (ih.mp t),?_⟩
      rintro (rfl|t)
      · exact h
      exact ih.mpr t
    rw [List.mem_cons,ih]

theorem nodup (K : List Λ) : (uniqueList K).Nodup := by
  induction K with
  | nil => exact .nil
  | cons x l ih =>
    rw [uniqueList]
    split
    · exact ih
    rename_i t
    exact List.nodup_cons.mpr ⟨t,ih⟩

theorem point (K : List Λ) (a : Λ) :
    acc K (fun b => mark (b = a)) = (K.count a : Int) := by
  induction K with
  | nil => rfl
  | cons b l ih =>
    simp only [acc,List.map_cons,List.sum_cons,List.count_cons,Int.natCast_add,
      beq_iff_eq] at ih ⊢
    rw [ih,Int.add_comm]
    by_cases e : b = a <;> simp [e,mark]

theorem single (nd : K.Nodup) (P : Λ → Prop) (a : Λ) (m : a ∈ K)
    (t : P a) (h : ∀ b ∈ K, P b → b = a) :
    acc K (fun b => mark (P b)) = 1 := by
  rw [SignedSum.change (g := fun b => mark (b=a)) (fun b u => by
    rw [show P b ↔ b = a from ⟨h b u,fun e => e.symm ▸ t⟩]),point,nd.count,ite_eq_left m]
  rfl

end Xinghan.Joint.AngleCount
