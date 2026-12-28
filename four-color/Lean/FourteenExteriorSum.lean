import FourteenExteriorBasic

/-! 将总和的普法夫式展开为不重复的面偶之和。总量为奇数，必有一个面偶的四维行列式为奇数。 -/

namespace Xinghan.Joint.Exterior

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
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

variable {J : V → Point} {X Z : Six} {P Q R : Point}

def tile (J : V → Point) (f : Face V) : Six :=
  minors (delta (J f.1) (J f.2.1)) (delta (J f.1) (J f.2.2))

def tiles (J : V → Point) : List (Face V) → Six
  | [] => blank
  | f :: fs => plus (tile J f) (tiles J fs)

def meets (X : Six) (J : V → Point) (fs : List (Face V)) :=
  (fs.map fun f => volume X (tile J f)).sum

def pairs (J : V → Point) : List (Face V) → Int
  | [] => 0
  | f :: fs => meets (tile J f) J fs + pairs J fs

theorem expand (X : Six) (J : V → Point) (fs : List (Face V)) :
    volume X (tiles J fs) = meets X J fs := by
  induction fs with
  | nil => simp [tiles,volume,blank,meets]
  | cons f fs ih =>
    simp only [tiles,linear,ih,meets,List.map_cons,List.sum_cons]

theorem bill (J : V → Point) (fs : List (Face V)) : pairs J fs = pf (tiles J fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [pairs,tiles,polarized,ih,expand]
    have h : pf (tile J f) = 0 := plucker _ _
    rw [h]
    omega

theorem even_row (h : ∀ g ∈ fs, volume X (tile J g) % 2 = 0) :
    meets X J fs % 2 = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have e := h f List.mem_cons_self
    have k := ih fun g t => h g (List.mem_cons_of_mem _ t)
    simp only [meets,List.map_cons,List.sum_cons] at k ⊢
    omega

theorem even_pairs (h : ∀ f ∈ fs, ∀ g ∈ fs, volume (tile J f) (tile J g) % 2 = 0) :
    pairs J fs % 2 = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have a := ih fun i k j u => h i (List.mem_cons_of_mem _ k) j (List.mem_cons_of_mem _ u)
    have b := even_row (J := J) (fs := fs) fun j u =>
      h f List.mem_cons_self j (List.mem_cons_of_mem _ u)
    rw [pairs]
    omega

theorem exists_odd (b : pf (tiles J fs) % 2 = 1) :
    ∃ f ∈ fs, ∃ g ∈ fs, volume (tile J f) (tile J g) % 2 = 1 := by
  refine Classical.byContradiction fun k => ?_
  rw [← bill] at b
  have h : ∀ f ∈ fs, ∀ g ∈ fs, volume (tile J f) (tile J g) % 2 = 0 := by
    intro f i g j
    have a : volume (tile J f) (tile J g) % 2 ≠ 1 := fun u => k ⟨f,i,g,j,u⟩
    omega
  have r := even_pairs h
  omega

end Xinghan.Joint.Exterior
