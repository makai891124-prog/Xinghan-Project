import FourteenBoundaryParityResult

/-! 三次只读两点恰好测出三点同时相等的份额。保留核上全部符号的重数。 -/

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


def fixedEdge (s : List V) (D : List (Edge V)) (x y : V) :=
  ∀ p ∈ switchCube s, kernel D p → p x = p y

noncomputable def ties (s : List V) (D : List (Edge V)) (x y z : V) :=
  mark (fixedEdge s D x y) + mark (fixedEdge s D y z) + mark (fixedEdge s D z x)

noncomputable def flatCount (s : List V) (D : List (Edge V)) (x y z : V) :=
  acc (switchCube s) fun p => mark (p x = p y ∧ p x = p z) * mark (kernel D p)

theorem same_sign (p : V → Bool) (x y z : V) :
    1 + PairReading.read x y p + PairReading.read y z p + PairReading.read z x p =
      4 * mark (p x = p y ∧ p x = p z) := by
  by_cases a : p x = p y
  · by_cases b : p x = p z
    · simp [PairReading.read,mark,← a,b]
    · simp [PairReading.read,mark,← a,b,Ne.symm b]
  by_cases b : p x = p z
  · simp [PairReading.read,mark,← b,a,Ne.symm a]
  have c := Gauge.bit_unique a b
  simp [PairReading.read,mark,c,b,Ne.symm b]

theorem one_edge (nd : s.Nodup) (D : List (Edge V)) (x y : V) :
    acc (switchCube s) (fun p => PairReading.read x y p * mark (kernel D p)) =
       size s D * mark (fixedEdge s D x y) := by
  rw [Probes.eliminate nd (PairReading.char x y),PairReading.same]
  rfl

theorem ratio (nd : s.Nodup) (D : List (Edge V)) (x y z : V) :
    size s D * (1 + ties s D x y z) = 4 * flatCount s D x y z := by
  have h : acc (switchCube s) (fun p =>
      (1 + PairReading.read x y p + PairReading.read y z p + PairReading.read z x p) * mark (kernel D p))
      = 4 * flatCount s D x y z := by
    simp only [same_sign,flatCount,Int.mul_assoc,SignedSum.factor]
  simp only [Int.add_mul,Int.one_mul,acc,sum_add] at h
  change size s D + acc _ _ + acc _ _ + acc _ _ = _ at h
  rw [one_edge nd,one_edge nd,one_edge nd] at h
  rw [ties,Int.mul_add,Int.mul_one,Int.mul_add,Int.mul_add]
  omega

end Xinghan.Joint.TriangleRatio
