import FourteenKernelMatrixResult

/-! 将任意一个核向量加到整簇读数上。加法是逐点异或，原图的共同端点始终只读一次。 -/

namespace Xinghan.Joint.Probes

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

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}


theorem total_mod (D : List (Edge V)) (h : ∀ x y, W x y % 2 = U x y % 2) :
    total D W % 2 = total D U % 2 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    rw [total_cons,total_cons]
    have := h x y
    omega

theorem xor_add (a b : Bool) : one (a ^^ b) % 2 = (one a + one b) % 2 := by
  have := xor_read a b
  omega

theorem row_sum (p q : V → Bool) (D : List (Edge V)) (x : V) :
    row D (opposite (shift p q)) x % 2 =
      (row D (opposite q) x + row D (opposite p) x) % 2 := by
  unfold row
  rw [← total_add]
  apply total_mod
  intro y z
  have k := xor_add (q y) (p y)
  have r := xor_add (q z) (p z)
  simp only [opposite,shift]
  split <;> split <;> omega

theorem shift_kernel (u : kernel D p) (q : V → Bool) :
    kernel D (shift p q) ↔ kernel D q := by
  unfold kernel balanced
  simp only [row_sum]
  constructor
  · intro w x
    have a := w x
    have b := u x
    omega
  · intro w x
    have a := w x
    have b := u x
    omega

structure character (χ : (V → Bool) → Int) : Prop where
  sign : ∀ p, χ p = 1 ∨ χ p = -1
  linear : ∀ p q, χ (shift p q) = χ p * χ q

def silent (s : List V) (D : List (Edge V)) (χ : (V → Bool) → Int) :=
  ∀ p ∈ switchCube s, kernel D p → χ p = 1

theorem eliminate (nd : s.Nodup) (h : character χ) (D : List (Edge V)) :
    acc (switchCube s) (fun p => χ p * mark (kernel D p)) =
      size s D * mark (silent s D χ) := by
  by_cases u : silent s D χ
  · rw [show mark (silent s D χ) = 1 by simp [mark,u],Int.mul_one]
    apply SignedSum.change
    intro p m
    by_cases k : kernel D p
    · simp [u p m k]
    · simp [mark,k]
  have ex : ∃ p ∈ switchCube s, kernel D p ∧ χ p = -1 := by
    apply Classical.byContradiction
    intro n
    exact u fun p m k => (h.sign p).resolve_right (fun w => n ⟨p,m,k,w⟩)
  obtain ⟨p,m,k,w⟩ := ex
  have r := translate nd m (fun q => χ q * mark (kernel D q))
  simp only [h.linear,w,shift_kernel k,Int.mul_assoc] at r
  rw [SignedSum.factor] at r
  rw [show mark (silent s D χ) = 0 by simp [mark,u],Int.mul_zero]
  omega

end Xinghan.Joint.Probes
