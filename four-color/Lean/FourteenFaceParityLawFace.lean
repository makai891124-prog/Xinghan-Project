import FourteenFaceParityLawProjection

/-! 三个点的核读数构成一个实际等价关系。因此三条边中的同值边数只能为零、一或三。 -/

namespace Xinghan.Joint.FaceParityLaw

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

open TriangleRatio (fixedEdge)


def openFace (s : List V) (D : List (Edge V)) (f : Face V) :=
  free s D f.1 f.2.1 f.2.2

theorem trans (a : tied D x y) (b : tied D y z) : tied D z x :=
  fun p k => ((a p k).trans (b p k)).symm

theorem one_face (nd : s.Nodup) (a : inside s D) (h : LayerBudget.valid s f₁) :
    total (sides f₁) (fun x y => mark (tied D x y)) % 2 =
      mark (¬ openFace s D f₁) % 2 := by
  obtain ⟨x,y,z⟩ := f₁
  obtain ⟨i,j,l,_⟩ := h
  have r (b c : V) (m : b ∈ s) (n : c ∈ s) : fixedEdge s D b c ↔ tied D b c :=
    ⟨TriangleRatio.to_global a nd m n,fun e p _ => e p⟩
  have p := trans (D := D) (x := x) (y := y) (z := z)
  have q := trans (D := D) (x := y) (y := z) (z := x)
  have t := trans (D := D) (x := z) (y := x) (z := y)
  simp only [sides,total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Int.add_zero,
    openFace,free,r x y i j,r y z j l,r z x l i,mark]
  grind only

theorem add (nd : s.Nodup) (a : inside s D) (h : LayerBudget.real s ts) :
    total (ts.flatMap sides) (fun x y => mark (tied D x y)) % 2 =
      acc ts (fun f => mark (¬ openFace s D f)) % 2 := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    have k := one_face nd a (h f List.mem_cons_self)
    have r := ih (fun g i => h g (List.mem_cons_of_mem _ i))
    rw [List.flatMap_cons,total_append]
    change _ = (mark (¬ openFace s D f) + acc ts (fun z => mark (¬ openFace s D z))) % 2
    omega

end Xinghan.Joint.FaceParityLaw
