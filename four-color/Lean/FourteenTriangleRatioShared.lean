import FourteenTriangleRatioCount

/-! 三点同值的公共部分不受切换影响。三点皆可分时，切换恰好只留下这个公共部分。 -/

namespace Xinghan.Joint.TriangleRatio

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

open FaceExpansion (weight)
open KernelThreads (tied)


theorem shared (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z) :
    flatCount s D x y z = flatCount s D' x y z := by
  apply SignedSum.change
  intro p _
  by_cases k : p x = p y ∧ p x = p z
  · rw [FacePair.stable a b nd t k.1 k.2]
  · simp [mark,k]

theorem divide (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z) :
    size s D * (1 + ties s D x y z) = size s D' * (1 + ties s D' x y z) := by
  rw [ratio nd,ratio nd,shared nd a b t]

theorem nonnegative (s : List V) (D : List (Edge V)) (x y z : V) : 0 ≤ ties s D x y z :=
  Int.add_nonneg (Int.add_nonneg (marked _) (marked _)) (marked _)

theorem ceiling (s : List V) (D : List (Edge V)) (x y z : V) : ties s D x y z ≤ 3 := by
  have h (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> omega
  have i := h (fixedEdge s D x y)
  have k := h (fixedEdge s D y z)
  have l := h (fixedEdge s D z x)
  unfold ties
  omega

theorem factor_four (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z) :
    size s D ≤ 4 * size s D' := by
  have h := Int.mul_le_mul_of_nonneg_left
    (show 1 ≤ 1 + ties s D x y z by have := nonnegative s D x y z; omega)
    (Int.le_of_lt (Alternating.exists_zero s D))
  rw [Int.mul_one,divide nd a b t] at h
  rw [Int.mul_comm]
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (by have := ceiling s D' x y z; omega)
    (Int.le_of_lt (Alternating.exists_zero s D')))

theorem opposite (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (p₀ : p ∈ switchCube s) (q₀ : q ∈ switchCube s) (r : kernel D p) (u : kernel D' q) :
    form (sides (x,y,z)) q p = 1 := by
  have h := (Alternating.iff_kernel b nd q).mp u p p₀
  rwa [t q p,Alternating.exchanged D q p,(Alternating.iff_kernel a nd p).mp r q q₀,
    Int.one_mul] at h

theorem caught (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (q₀ : q ∈ switchCube s) (u : kernel D' q) (h : q x = q y) (k : q x ≠ q z) :
    fixedEdge s D x y := by
  intro p m r
  have v := opposite nd a b t m q₀ r u
  rw [FacePair.equal_first h,ite_eq_right k] at v
  simpa [PairReading.read] using v

end Xinghan.Joint.TriangleRatio
