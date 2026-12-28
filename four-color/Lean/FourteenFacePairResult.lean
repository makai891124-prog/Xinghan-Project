import FourteenFacePairShear

/-! 一条边在整张核上同值，切换含它的三角形以后，核大小不会变小。 -/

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


theorem mono (h : ∀ p ∈ switchCube s, kernel D p → kernel D' p) : size s D ≤ size s D' := by
  let f := fun p => mark (kernel D' p) - mark (kernel D p)
  have n : 0 ≤ acc (switchCube s) f := by
    apply nn
    intro p m
    by_cases k : kernel D p
    · simp [f,mark,k,h p m k]
    simp only [f,show mark (kernel D p) = 0 by simp [mark,k],Int.sub_zero]
    exact marked _
  have g : acc (switchCube s) (fun p => f p + mark (kernel D p)) = size s D' := by
    simp [f,size]
  rw [acc,sum_add] at g
  change acc _ _ + size s D = size s D' at g
  omega

theorem bijection (a : inside s D) (b : inside s D') (nd : s.Nodup) (t : flip D D' x y z)
    (h : tied D x y) (k : kernel D p) (e : p x ≠ p z) (m : p ∈ switchCube s) :
    size s D = size s D' := by
  obtain ⟨q,n,u,v,f⟩ := normalize a nd h k e m
  have g := IndependentFields.reindex (Xinghan.Fixed.cube_nodup nd) (T := shear x z q)
    (twice v) (fun _ l => kept n l x z) (fun p => mark (kernel D' p))
  refine Eq.trans ?_ g
  apply SignedSum.change
  intro p l
  rw [preserved a b nd t h n u v f l]

theorem capacity (a : inside s D) (b : inside s D') (nd : s.Nodup) (t : flip D D' x y z)
    (h : tied D x y) : size s D ≤ size s D' := by
  by_cases k : ∃ p ∈ switchCube s, kernel D p ∧ p x ≠ p z
  · obtain ⟨p,m,r,v⟩ := k
    exact Int.le_of_eq (bijection a b nd t h r v m)
  apply mono
  intro p m r
  have e : p x = p z := Classical.byContradiction fun n => k ⟨p,m,r,n⟩
  exact (stable a b nd t (h p r) e).mp r

end Xinghan.Joint.FacePair
