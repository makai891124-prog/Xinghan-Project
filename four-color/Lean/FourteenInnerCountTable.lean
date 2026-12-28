import FourteenInnerCountSeal

/-! 合并外部之后，新表恰有一个参考项和原表中全部从未触边的标签。 -/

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

noncomputable def hidden (E : List (Edge V)) (Y : Seat → V) (C : Weave Λ V fs D) :=
  (labels E C).filter (fun a => decide (¬visible Y C a))

theorem inside (E : List (Edge V)) (Y : Seat → V) (C : Weave Λ V fs D) {a : Λ} :
    a ∈ hidden E Y C ↔ a ∈ labels E C ∧ ¬ visible Y C a := by
  simp only [hidden,List.mem_filter,decide_eq_true_iff]

theorem map_labels (Y : Seat → V) (C : Weave Λ V fs D) {a : Λ} :
    a ∈ labels E (merge Y C) ↔ ∃ b ∈ labels E C, unify Y C b = a := by
  simp only [labels,AngleCount.inside_list,List.mem_map,at_value]
  constructor
  · rintro ⟨i,k,rfl⟩
    exact ⟨_,⟨i,k,rfl⟩,rfl⟩
  rintro ⟨b,⟨i,k,rfl⟩,rfl⟩
  exact ⟨i,k,rfl⟩

theorem counted (C : Weave Λ V fs D) (w : Completion.scene G s v Y fs)
    (j : presents (cut G v) E) {a : Λ} :
    a ∈ labels E (merge Y C) ↔ a ∈ C.base (Y .p) :: hidden E Y C := by
  rw [map_labels,List.mem_cons,inside]
  constructor
  · rintro ⟨b,k,rfl⟩
    by_cases t : visible Y C b
    · exact .inl (ite_eq_left t)
    rw [unify,ite_eq_right t]
    exact .inr ⟨k,t⟩
  rintro (rfl|⟨k,t⟩)
  · exact ⟨_,AngleCount.outer C w j .p,ite_eq_left (seen _ _ _)⟩
  exact ⟨_,k,ite_eq_right t⟩

theorem length (C : Weave Λ V fs D) (w : Completion.scene G s v Y fs)
    (j : presents (cut G v) E) :
    (labels E (merge Y C)).length = (hidden E Y C).length + 1 := by
  have a : (labels E (merge Y C)).Nodup := AngleCount.nodup _
  have b : (C.base (Y .p) :: hidden E Y C).Nodup := by
    refine List.nodup_cons.mpr ⟨fun t => ((inside _ _ _).mp t).2 (seen _ _ _),?_⟩
    exact (AngleCount.nodup _).sublist (List.filter_sublist)
  exact Nat.le_antisymm (a.length_le_of_subset fun _ => (counted C w j).mp)
    (b.length_le_of_subset fun _ => (counted C w j).mpr)

end Xinghan.Joint.InnerCount
