import FourteenTopLayerInterior

/-! 选中所有面时，只剩五环。每个核向量在外圈取常值，内部的值可以随意取。 -/

namespace Xinghan.Joint.TopLayer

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


theorem rim_row (w : Completion.scene G s v Y fs) (W : V → V → Int) (x : V) :
    row (fs.flatMap sides) W x % 2 = row (border Y) W x % 2 := by
  obtain ⟨D,h⟩ := w.shortest.1.2
  let T := fun i j => (if i = x then W i j else 0) + (if j = x then W j i else 0)
  have r : total (D.map Prod.swap) T = total D T := by
    rw [Area.reversed]
    exact total_on fun _ _ _ => Int.add_comm _ _
  change total (fs.flatMap sides) T % 2 = total (border Y) T % 2
  rw [Surgery.perm_total h,total_append,total_append,r]
  omega

theorem row_at (w : Completion.scene G s v Y fs) (p : V → Bool) (i : Seat) :
    row (border Y) (SignedSum.opposite p) (Y (next i)) =
      one (p (Y i)) + one (p (Y (next (next i)))) := by
  cases i <;> simp [row,border,next,SignedSum.opposite,total,(CutPath.rim_inj w.wheel).eq_iff,
    Int.add_comm]

theorem constant (w : Completion.scene G s v Y fs) (p : V → Bool) :
    kernel (fs.flatMap sides) p ↔ ∀ i, p (Y i) = p (Y .p) := by
  constructor
  · intro h
    have two (i : Seat) : p (Y i) = p (Y (next (next i))) := by
      have e := h (Y (next i))
      rw [rim_row w,row_at w] at e
      exact Classical.byContradiction fun n => by have := (distinct _ _).mpr n; omega
    intro i
    have a := two .p
    have b := two .r
    have d := two .t
    have f := two .q
    simp only [next] at a b d f
    cases i <;> grind only
  intro h x
  rw [rim_row w]
  by_cases e : exterior Y x
  · obtain ⟨i,rfl⟩ := e
    obtain ⟨j,k⟩ : ∃ j, next j = i :=
      ⟨next (next (next (next i))),Shadow.cycle i⟩
    rw [← k,row_at w,h j,h (next (next j))]
    omega
  have b (i : Seat) : Y i ≠ x := fun l => e ⟨i,l.symm⟩
  simp [row,border,b,total]

end Xinghan.Joint.TopLayer
