import FourteenFacePairResponse

/-! 沿共同边做一次可逆换元。若同一条边上的第三点仍能被一份核向量分开，手术前后两张核一一对应。 -/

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


def shear (x z : V) (q p : V → Bool) := if p x = p z then p else shift q p

theorem twice (r : q x = q z) (p : V → Bool) : shear x z q (shear x z q p) = p := by
  by_cases v : p x = p z
  · simp [shear,v]
  funext i
  simp [shear,shift,r,v]

theorem kept (m : q ∈ switchCube s) (n : p ∈ switchCube s) (x z : V) :
    shear x z q p ∈ switchCube s := by
  unfold shear
  split
  · exact n
  exact agreement m n

theorem preserved (a : inside s D) (b : inside s D') (nd : s.Nodup) (t : flip D D' x y z)
    (h : tied D x y) (m : q ∈ switchCube s) (e : q x = q y) (f : q x = q z)
    (k : realizes s D q (PairReading.read x y)) (n : p ∈ switchCube s) :
    kernel D p ↔ kernel D' (shear x z q p) := by
  have g (p : V → Bool) (n : p ∈ switchCube s) (u : kernel D' p) : p x = p y := by
    have l := (Alternating.iff_kernel b nd p).mp u q m
    rw [Alternating.exchanged,t q p,equal_first e,ite_eq_left f,Int.mul_one] at l
    rw [k p n] at l
    simpa [PairReading.read] using l
  have both : shear x z q p x = shear x z q p y → p x = p y := by
    unfold shear
    split <;> simp [shift,e]
  have r : p x = p y ∨ (¬ kernel D p ∧ ¬ kernel D' (shear x z q p)) := by
    by_cases u : p x = p y
    · exact .inl u
    · exact .inr ⟨fun l => u (h p l),fun l => u (both (g _ (kept m n x z) l))⟩
  rcases r with u|⟨l,w⟩
  · by_cases o : p x = p z
    · rw [shear,ite_eq_left o]; exact stable a b nd t u o
    rw [shear,ite_eq_right o,Alternating.iff_kernel a nd,Alternating.iff_kernel b nd]
    have i : shift q p x = shift q p y := by simp [shift,u,e]
    have j : shift q p x ≠ shift q p z := by simp [shift,f,o]
    have l (r) (m : r ∈ switchCube s) : form D' (shift q p) r = form D p r := by
      rw [t _ _,equal_first i,ite_eq_right j,Alternating.split_left,k r m]
      have d := (PairReading.char x y).sign r
      change PairReading.read x y r = 1 ∨ PairReading.read x y r = -1 at d
      rcases d with d|d <;> rw [d] <;> grind
    constructor <;> intro n r m <;> have w := n r m <;> rw [l r m] at * <;> assumption
  · simp [l,w]

end Xinghan.Joint.FacePair
