import FourteenAngleCountSum

/-! 沿边只记实际出现的两个角。同一标签重复经过多个位置只计一次，反向由交换规则唯一决定。 -/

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

abbrev Tag (V : Type) := Slot V → Prop

def ends (e : Edge V) : List (Slot V) := [first e.1 e.2,last e.1 e.2]

noncomputable def labels (E : List (Edge V)) (M : Weave Λ V fs D) :=
  uniqueList ((E.flatMap ends).map (value M))

theorem occurs (M : Weave Λ V fs D) :
    a₁ ∈ labels E M ↔
      ∃ x y, (x,y) ∈ E ∧ (M.first x y = a₁ ∨ M.last x y = a₁) := by
  rw [labels,inside_list,List.mem_map]
  constructor
  · rintro ⟨i,m,rfl⟩
    obtain ⟨⟨x,y⟩,h,b⟩ := List.mem_flatMap.mp m
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl
    · exact ⟨_,_,h,.inl rfl⟩
    exact ⟨_,_,h,.inr rfl⟩
  rintro ⟨x,y,h,rfl|rfl⟩
  · exact ⟨first x y,List.mem_flatMap.mpr ⟨_,h,by simp [ends]⟩,rfl⟩
  exact ⟨last x y,List.mem_flatMap.mpr ⟨_,h,by simp [ends]⟩,rfl⟩

theorem present (M : Weave Λ V fs D) (j : presents G E) (e : G.edge x y) :
    M.first x y ∈ labels E M ∧ M.last x y ∈ labels E M := by
  have u (a b : V) (h : (a,b) ∈ E) :
      M.first a b ∈ labels E M ∧ M.last a b ∈ labels E M :=
    ⟨(occurs M).mpr ⟨a,b,h,.inl rfl⟩,(occurs M).mpr ⟨a,b,h,.inr rfl⟩⟩
  rcases (j x y).mpr e with h|h
  · exact u _ _ h
  by_cases t : link D x y
  · rw [(M.cross _ _ t).1,(M.cross _ _ t).2]
    exact u _ _ h
  rw [(M.stay _ _ t).1,(M.stay _ _ t).2]
  exact (u _ _ h).symm

theorem outer (M : Weave Λ V fs D) (w : Completion.scene G s v Y fs)
    (j : presents (cut G v) E) (i : Seat) : M.base (Y i) ∈ labels E M := by
  have h := (present M j ((cut G v).symm (w.wheel.edge i))).2
  rwa [(M.outside _ _ (CutPath.actual w i).2).2] at h

theorem injective (M : Weave Λ V fs D) (j : presents G E)
    (a : κ ∈ switchCube (labels E M)) (b : μ ∈ switchCube (labels E M))
    (r : sameOn G (readAs M κ) (readAs M μ)) : κ = μ := by
  funext z
  by_cases h : z ∈ labels E M
  · obtain ⟨x,y,m,t⟩ := (occurs M).mp h
    have q := r x y ((j x y).mp (.inl m))
    rcases t with rfl|rfl
    · exact q.1
    exact q.2
  rw [cube_off a h,cube_off b h]

end Xinghan.Joint.AngleCount
