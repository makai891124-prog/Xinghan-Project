import FourteenFaceExpansionFaces

/-! 直接从三角面容斥得到四色着色数。边游离在面表之外时不使用此结论。 -/

namespace Xinghan.Joint.FaceExpansion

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


noncomputable def weight (s : List V) (ts : List (Face V)) :=
  size s (ts.flatMap sides)

noncomputable def signed (s : List V) (ts : List (Face V)) :=
  (-1 : Int) ^ ts.length * weight s ts

noncomputable def partition (s : List V) (fs : List (Face V)) :=
  acc (parts fs) (signed s)

theorem subset (h : ts ⊆ fs) : ts.flatMap sides ⊆ fs.flatMap sides := by
  intro e m
  obtain ⟨f,i,j⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨f,h i,j⟩

theorem identity (a : inside s (fs.flatMap sides)) (nd : s.Nodup) :
    2 ^ fs.length * number s (fs.flatMap sides) = 2 ^ s.length * partition s fs := by
  unfold number IndependentFields.completions partition
  rw [← SignedSum.factor,← SignedSum.factor]
  have h (p : V → Bool) : 2 ^ fs.length * acc (switchCube s)
      (fun q => mark (proper (fs.flatMap sides) p q)) =
      acc (parts fs) (fun ts => acc (switchCube s) fun q => summand ts p q) := by
    rw [← SignedSum.factor]
    simp only [← faces]
    exact exchange _ _ _
  simp only [h]
  rw [exchange]
  apply SignedSum.change
  intro ts m
  have u := subset (SignedSum.selected.mp m).subset
  exact fixed (fun x y k => a x y (u k)) nd

theorem edge_table (w : Completion.scene G s v Y fs) : presents (cut G v) (fs.flatMap sides) := by
  intro x y
  rw [← w.edges x y]
  simp only [Support.touches,AdjacencySum.link,List.mem_flatMap,Core.uses]
  grind

theorem exact (w : Completion.scene G s v Y fs) :
    2 ^ fs.length * number (s.erase v) (fs.flatMap sides) =
      2 ^ (s.erase v).length * partition (s.erase v) fs := by
  have h : Supports (cut G v) (s.erase v) := cut_support w.supp
  exact identity (AdjacencySum.contains h (edge_table w)) h.1

end Xinghan.Joint.FaceExpansion
