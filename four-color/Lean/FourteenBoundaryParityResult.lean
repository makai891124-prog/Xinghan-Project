import FourteenBoundaryParityRows

/-! 从负项的奇数张面中删掉一张。共用一条能同时固定所有读数的边，删后变成不轻的正项。 -/

namespace Xinghan.Joint.BoundaryParity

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


theorem side (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) (n : ts.length % 2 = 1) :
    ∃ x y, (x,y) ∈ ts.flatMap sides ∧ (y,x) ∉ ts.flatMap sides ∧
      tied (ts.flatMap sides) x y := by
  have a : Supports (cut G v) (s.erase v) := cut_support w.supp
  obtain ⟨x,y,i,t⟩ := forced w (AdjacencySum.present a) (AdjacencySum.once a.1 _) u n
  rcases i with ⟨g,l⟩|⟨l,g⟩
  · exact ⟨x,y,g,l,t⟩
  exact ⟨y,x,g,l,fun p m => (t p m).symm⟩

theorem remove (l r : List (Face V)) (x y z : V) :
    flip ((l ++ (x,y,z)::r).flatMap sides) ((l++r).flatMap sides) x y z := by
  apply FacePair.flip.back
  intro p q
  simp only [List.flatMap_append,List.flatMap_cons,Alternating.append]
  ac_rfl

theorem use_edge (l r : List (Face V)) (h : (x,y) ∈ sides f₁) :
    ∃ z, flip ((l ++ f₁::r).flatMap sides) ((l++r).flatMap sides) x y z := by
  obtain ⟨a,b,c⟩ := f₁
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,remove _ _ _ _ _⟩
  · exact ⟨_,(remove _ _ _ _ _).roll⟩
  · exact ⟨_,(remove _ _ _ _ _).roll.roll⟩

theorem supports (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    inside (s.erase v) (ts.flatMap sides) :=
  fun x y i => AdjacencySum.contains (cut_support w.supp) (FaceExpansion.edge_table w)
    x y ((side_sub u).subset i)

def removable (l : List V) (ts : List (Face V)) :=
  ∃ a f b, ts = a ++ f::b ∧ (a++b).length % 2 = 0 ∧
    FaceExpansion.weight l ts ≤ FaceExpansion.weight l (a++b)

theorem delete_one (w : Completion.scene G s v Y fs) (u : ts.Sublist fs)
    (n : ts.length % 2 = 1) : removable (s.erase v) ts := by
  obtain ⟨x,y,e,_,t⟩ := side w u n
  obtain ⟨f,m,k⟩ := List.mem_flatMap.mp e
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  have r : (a++b).Sublist (a ++ f::b) :=
    (List.Sublist.refl a).append ((List.Sublist.refl b).cons f)
  obtain ⟨z,j⟩ := use_edge a b k
  refine ⟨a,f,b,rfl,?_,FacePair.capacity (supports w u) (supports w (r.trans u))
    (w.supp.1.erase _) j t⟩
  simp only [List.length_append,List.length_cons] at n ⊢
  omega

end Xinghan.Joint.BoundaryParity
