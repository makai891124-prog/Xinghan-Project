import FourteenTriangleRatioShared

/-! 精确分出不增不减、四倍与四分之一。依据只是三个位置在核中能否彼此区分。 -/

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


def free (s : List V) (D : List (Edge V)) (x y z : V) :=
  ¬fixedEdge s D x y ∧ ¬fixedEdge s D y z ∧ ¬fixedEdge s D z x

theorem zero_iff : ties s D x y z = 0 ↔ free s D x y z := by
  simp only [ties,free,mark]
  split <;> split <;> split <;> simp_all

theorem collapse (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (k : free s D x y z) (q₀ : q ∈ switchCube s) (u : kernel D' q) :
    q x = q y ∧ q x = q z := by
  by_cases h : q x = q y
  · exact ⟨h,Classical.byContradiction fun v => k.1 (caught nd a b t q₀ u h v)⟩
  by_cases v : q y = q z
  · exact (k.2.1 (caught nd a b t.roll q₀ u v (Ne.symm h))).elim
  have w := Gauge.bit_unique v (Ne.symm h)
  exact (k.2.2 (caught nd a b t.roll.roll q₀ u w (Ne.symm v))).elim

theorem quarter (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (k : free s D x y z) :
    size s D = 4 * size s D' := by
  have r := divide nd a b t
  have e := fun q m h => collapse nd a b t k (q := q) m h
  have i : fixedEdge s D' x y := fun q m h => (e q m h).1
  have j : fixedEdge s D' y z := fun q m h => (e q m h).1.symm.trans (e q m h).2
  have l : fixedEdge s D' z x := fun q m h => (e q m h).2.symm
  have u : ties s D' x y z = 3 := by simp [ties,mark,i,j,l]
  rw [zero_iff.mpr k,u] at r
  omega

theorem to_global (a : inside s D) (nd : s.Nodup)
    (m : x ∈ s) (n : y ∈ s) (h : fixedEdge s D x y) : tied D x y := by
  intro p k
  obtain ⟨q,r,v⟩ := cube_matches s p
  have l : kernel D q := by
    apply (Alternating.iff_kernel a nd q).mpr
    intro t u
    have f : form D q t = form D p t := by
      unfold form
      apply congrArg phase
      apply total_on
      intro i j e
      simp only [atEnd,SignedSum.opposite,v i (a i j e).1,v j (a i j e).2]
    rw [f]
    exact (Alternating.iff_kernel a nd p).mp k t u
  rw [← v x m,← v y n]
  exact h q r l

theorem dominate (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (i : x ∈ s) (j : y ∈ s) (l : z ∈ s) (k : ¬free s D x y z) : size s D ≤ size s D' := by
  by_cases w : fixedEdge s D x y
  · exact FacePair.capacity a b nd t (to_global a nd i j w)
  by_cases r : fixedEdge s D y z
  · exact FacePair.capacity a b nd t.roll (to_global a nd j l r)
  exact FacePair.capacity a b nd t.roll.roll (to_global a nd l i
    (Classical.byContradiction fun u => k ⟨w,r,u⟩))

end Xinghan.Joint.TriangleRatio
