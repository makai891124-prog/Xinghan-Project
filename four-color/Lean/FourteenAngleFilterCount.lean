import FourteenMixedFacesResult

/-! 只在代表同一份报告时比较筛选条件。条件既可在顶点上读，也可由角上的二值标价来读。 -/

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

theorem count (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (c : closed D)
    (P : (V → Bool) → Prop) (F : Weave Bool V fs D → Prop)
    (rule : ∀ M p, represents (cut G v) Y M p → (F M ↔ P p)) :
    acc (switchCube (s.erase v)) (fun p => mark (kernel D p ∧ P p)) =
      acc (switchCube (labels E (classes fs D))) (fun k => mark (F (readAs (classes fs D) k))) := by
  let C := classes fs D
  let T := fun k p => kernel D p ∧ P p ∧ represents (cut G v) Y (readAs C k) p
  refine AngleCount.filtered _ _ (w.supp.1.erase v) (AngleCount.nodup _) _ _ T ?_ ?_ ?_
  · exact fun k _ p _ h => ⟨⟨h.1,h.2.1⟩,(rule _ _ h.2.2).mpr h.2.1⟩
  · intro k _ t
    obtain ⟨p,m,h,r⟩ := AngleField.backward w j d u c (readAs C k)
    refine ⟨p,m,⟨h,(rule _ _ r).mp t,r⟩,fun q b l => AngleField.vertex w l.2.2 r ?_ b m⟩
    exact fun _ _ _ => ⟨rfl,rfl⟩
  intro p _ h
  obtain ⟨M,r⟩ := AngleField.forward w j d u c h.1
  have t : coarser C M := fun _ _ a => CornerPath.constant M (CornerPath.equivalent.mp a)
  obtain ⟨k,m,b⟩ := AngleCount.represent w j t r
  exact ⟨k,m,⟨h.1,h.2,b⟩,fun a l q => AngleCount.injective C j l m (AngleField.unique w q.2.2 b)⟩

end Xinghan.Joint.AngleFilter
