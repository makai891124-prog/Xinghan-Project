import FourteenTriangleRatioFree

/-! 一张固定面把全部项配成对。权重相同时完全抵消，权重不同时可只保留三边都能分开的那一份。 -/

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


theorem ratio_cases (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (i : x ∈ s) (j : y ∈ s) (l : z ∈ s) :
    (free s D x y z ∧ ¬free s D' x y z ∧ size s D = 4 * size s D') ∨
    (¬free s D x y z ∧ free s D' x y z ∧ size s D' = 4 * size s D) ∨
    (¬free s D x y z ∧ ¬free s D' x y z ∧ size s D = size s D') := by
  by_cases r : free s D x y z
  · have u := quarter nd a b t r
    refine .inl ⟨r,fun k => ?_,u⟩
    have v := quarter nd b a t.back k
    have p := Alternating.exists_zero s D
    omega
  by_cases e : free s D' x y z
  · exact .inr (.inl ⟨r,e,quarter nd b a t.back e⟩)
  exact .inr (.inr ⟨r,e,Int.le_antisymm (dominate nd a b t i j l r)
    (dominate nd b a t.back i j l e)⟩)

theorem reduction (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (i : x ∈ s) (j : y ∈ s) (l : z ∈ s) :
    4 * (size s D - size s D') =
    3 * (mark (free s D x y z) * size s D - mark (free s D' x y z) * size s D') := by
  rcases ratio_cases nd a b t i j l with ⟨e,f,g⟩|⟨e,f,g⟩|⟨e,f,g⟩ <;>
    simp only [mark,e,f,ite_true,ite_false,Int.one_mul,Int.zero_mul] <;> omega

end Xinghan.Joint.TriangleRatio
