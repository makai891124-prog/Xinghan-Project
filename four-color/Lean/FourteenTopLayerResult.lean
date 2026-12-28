import FourteenTopLayerAll

/-! 按二次矩修正后，最大的负项从任何一个单面出口都无法足额转交。按四比一直接计权，同一项恰好消失。 -/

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


noncomputable def adjustedWeight (l : List V) (ts : List (Face V)) (Y : Seat → V) :=
  weight l ts * (2 + fixedPairs l ts Y)

theorem smaller (w : Completion.scene G s v Y fs)
    (h : loss (s.erase v) (fs.flatMap sides) (ts.flatMap sides)) :
    adjustedWeight (s.erase v) ts Y < adjustedWeight (s.erase v) fs Y := by
  have k := upper (s.erase v) ts Y
  unfold adjustedWeight weight
  rw [all_ten w]
  by_cases r : fixedPairs (s.erase v) ts Y = 10
  · rw [r]
    exact Int.mul_lt_mul_of_pos_right (strict_loss h (fun _ m => contained w r m)) (by decide)
  have a := Int.mul_lt_mul_of_pos_left (show 2 + fixedPairs (s.erase v) ts Y < 2 + 10 by omega)
    (Alternating.exists_zero (s.erase v) (ts.flatMap sides))
  exact Int.lt_of_lt_of_le a (Int.mul_le_mul_of_nonneg_right h.1 (by decide))

theorem odd (w : Completion.scene G s v Y fs) : fs.length % 2 = 1 := by
  have h := w.size
  omega

theorem every_deletion (w : Completion.scene G s v Y fs) (e : fs = us ++ f₁::vs) :
    adjustedWeight (s.erase v) (us++vs) Y < adjustedWeight (s.erase v) fs Y := by
  subst fs
  obtain ⟨x,y,z⟩ := f₁
  have u : (us++vs).Sublist (us++(x,y,z)::vs) :=
    (List.Sublist.refl us).append ((List.Sublist.refl vs).cons _)
  have f : CyclicFace (us++(x,y,z)::vs) x y z :=
    .inl (List.mem_append_right _ List.mem_cons_self)
  exact smaller w (one_delete w u f (BoundaryParity.remove us vs x y z))

theorem invisible (w : Completion.scene G s v Y fs) :
    MarkedFaces.localWeight (s.erase v) fs (minority Y) = 0 := by
  apply SignedSum.zero
  intro p _
  by_cases r : kernel (fs.flatMap sides) p
  · have h := (constant w p).mp r
    have u : level Y p = 5 * FiveMoment.spin (p (Y .p)) := by
      simp only [level,five,h]
      omega
    have k : minority Y p = 0 := by
      unfold minority mark
      rw [u]
      unfold FiveMoment.spin
      split <;> split <;> omega
    simp [k]
  simp [mark,r]

end Xinghan.Joint.TopLayer
