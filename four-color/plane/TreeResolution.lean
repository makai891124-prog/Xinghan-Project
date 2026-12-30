import TreeBias

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

variable {Z : Shape} {X Y : Stamp}

variable {u₀ u₁ u₂ : ℕ}


lemma ratio_arith (a : ℕ) (h : 16 ≤ a) :
    (25 * a - 20)^2 ≤ 25^2 * (a^2 - 4) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 25 * (16+t) - 20 = 380 + 25*t by omega,
    show (16+t)^2 - 4 = 252 + 32*t + t^2 by ring_nf; omega]
  ring_nf
  omega

lemma ratio_power (h : 0 < m) (k : ℕ) :
    (25 * 16^m - 20)^(2*k) ≤ 25^(2*k) * (16^(m*2) - 4)^k := by
  have i : 16 ≤ (16:ℕ)^m := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 16 by decide) h
  have e := Nat.pow_le_pow_left (ratio_arith (16^m) i) k
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul] at e
  exact e

theorem blind_barrier (w : Stamp → ℕ) (s : SwapBlind T w) (h : 0 < k) :
    4 * (adjustedTotal w (periodSize T*2*k))^2 ≤
      (16^(periodSize T*2)-4)^k * adjustedSquares w (periodSize T*2*k) := by
  have a : 0 < periodSize T := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have y := ratio_power a k
  have e := bias w s (k:=2*k) (by omega)
  rw [←mul_assoc (periodSize T) 2 k] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 25^(2*k) from Nat.pow_pos (by decide))
  calc
    _ ≤ _ := e
    _ ≤ _ := Nat.mul_le_mul_right _ y
    _ = _ := by rw [mul_assoc,mul_comm (25^(2*k))]

end Canopy

end Xinghan.Plane
