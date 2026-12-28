import FourteenLayerBudgetSingle

/-! 任意两张面至少保留空项的十六分之一。若有共边，至少保留四分之一。 -/

namespace Xinghan.Joint.LayerBudget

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


theorem two_in (i : valid s f₁) (j : valid s f₂) :
    inside s ([f₁,f₂].flatMap sides) := by
  intro x y m
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at m
  exact m.elim (supported i x y) (supported j x y)

theorem two (nd : s.Nodup) (i : valid s f₁) (j : valid s f₂) :
    weight s [] ≤ 16 * weight s [f₁,f₂] := by
  obtain ⟨x,y,z⟩ := f₂
  have q := two_in i j
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at q
  have h := TriangleRatio.factor_four nd (supported i) q (FacePair.flip.add _ x y z)
  unfold weight
  have r := single nd i
  unfold weight at r
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at r ⊢
  omega

theorem held (nd : s.Nodup) (i : valid s f₁) (h : (x,y) ∈ sides f₁) :
    tied (sides f₁) x y := by
  obtain ⟨u,v,w⟩ := f₁
  obtain ⟨a,b,c,e,f,g⟩ := i
  have h₁ : inside s (sides (u,v,w)) := supported ⟨a,b,c,e,f,g⟩
  have h₀ : inside s ([] : List (Edge V)) := by simp [inside]
  have p : flip [] (sides (u,v,w)) u v w := FacePair.flip.add [] u v w
  have j : free s [] u v w := ⟨separate a b e,separate b c f,separate c a g⟩
  have k := supported (s := s) (f₁ := (u,v,w)) ⟨a,b,c,e,f,g⟩ x y h
  apply TriangleRatio.to_global h₁ nd k.1 k.2
  intro q m r
  obtain ⟨l,t⟩ := TriangleRatio.collapse nd h₀ h₁ p j m r
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  grind only

theorem adjacent (nd : s.Nodup) (i : valid s f₁) (j : valid s f₂)
    (m : (x,y) ∈ sides f₁) (r : (y,x) ∈ sides f₂ ∨ (x,y) ∈ sides f₂) :
    weight s [f₁] ≤ weight s [f₁,f₂] := by
  have h := held nd i m
  have w : tied ([f₁].flatMap sides) x y := by simpa
  have a : inside s ([f₁].flatMap sides) := by simpa using supported i
  have t := two_in i j
  rcases r with r|r
  · obtain ⟨z,k⟩ := BoundaryParity.use_edge [f₁] [] r
    exact FacePair.capacity a t nd k.back.swap w
  obtain ⟨z,k⟩ := BoundaryParity.use_edge [f₁] [] r
  exact FacePair.capacity a t nd k.back w

end Xinghan.Joint.LayerBudget
