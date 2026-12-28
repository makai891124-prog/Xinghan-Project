import FourteenFacePairTriangle

/-! 切换三角形沿实际边的出现奇偶定义。第三点读数能改变时，可把响应向量标定成三点同值。 -/

namespace Xinghan.Joint.FacePair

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


def flip (D D' : List (Edge V)) (x y z : V) :=
  ∀ p q, form D' p q = form D p q * form (sides (x,y,z)) p q

theorem flip.back (h : flip D D' x y z) : flip D' D x y z := by
  intro p q
  rw [h p q,Int.mul_assoc,Alternating.square,Int.mul_one]

theorem flip.roll (h : flip D D' x y z) : flip D D' y z x := by
  intro p q
  rw [h p q,rotate]

theorem flip.swap (h : flip D D' x y z) : flip D D' y x z := by
  intro p q
  rw [h p q,reverse]

theorem flip.add (D : List (Edge V)) (x y z : V) :
    flip D (D ++ sides (x,y,z)) x y z :=
  Alternating.append D _

theorem stable (a : inside s D) (b : inside s D') (nd : s.Nodup) (t : flip D D' x y z)
    (i : p x = p y) (j : p x = p z) : kernel D p ↔ kernel D' p := by
  rw [Alternating.iff_kernel a nd,Alternating.iff_kernel b nd]
  simp only [t p,equal_first i,j,ite_true,Int.mul_one]

theorem agreement (w : p ∈ switchCube s) (m : q ∈ switchCube s) :
    shift p q ∈ switchCube s := by
  apply member.mpr
  intro x n
  simp [shift,cube_off w n,cube_off m n]

theorem normalize (a : inside s D) (nd : s.Nodup) (h : tied D x y)
    (k : kernel D p) (e : p x ≠ p z) (m : p ∈ switchCube s) :
    ∃ q ∈ switchCube s, q x = q y ∧ q x = q z ∧ realizes s D q (PairReading.read x y) := by
  obtain ⟨q,n,r,t⟩ := Alternating.response a nd h
  by_cases v : q x = q z
  · exact ⟨q,n,r,v,t⟩
  refine ⟨shift p q,agreement m n,?_,?_,?_⟩
  · simp [shift,h p k,r]
  · have g := IndependentFields.alternate e (q x) (q z)
    exact Classical.byContradiction fun w => v (g.mp w)
  intro f b
  rw [Alternating.split_left,(Alternating.iff_kernel a nd p).mp k f b,Int.one_mul,t f b]

end Xinghan.Joint.FacePair
