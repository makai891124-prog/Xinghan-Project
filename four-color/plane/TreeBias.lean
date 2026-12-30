import TreeMeter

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

lemma meter_budget (h : 0 < k) :
    4 * (∑ p ∈ accepted (periodSize T*k), (meter T k p)^2) ≤ (25 * 16^periodSize T - 20)^k := by
  have d : periodSize T ≤ periodSize T*k := Nat.le_mul_of_pos_right _ h
  have t : 0 < unitSize (periodSize T*k) ^ (periodSize T*k) := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ t
  calc
    _ = ∑ p ∈ accepted (periodSize T*k), coins (periodSize T*k) p * (meter T k p)^2 := by
      rw [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p e => ?_)
      rw [valid_stake e]
      ring
    _ ≤ ∑ p ∈ pool (periodSize T*k) (periodSize T*k), coins (periodSize T*k) p * (meter T k p)^2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := meter_cost d k


def adjustedTotal (w : Stamp → ℕ) (n : ℕ) := ∑ p ∈ accepted n, measured w p
def adjustedSquares (w : Stamp → ℕ) (n : ℕ) := ∑ p ∈ accepted n, (measured w p)^2

theorem bias (w : Stamp → ℕ) (s : SwapBlind T w) (h : 0 < k) :
    4 * (adjustedTotal w (periodSize T*k))^2 * 25^k ≤
      (25 * 16^periodSize T - 20)^k * adjustedSquares w (periodSize T*k) := by
  have d : periodSize T ≤ periodSize T*k := Nat.le_mul_of_pos_right _ h
  have c := Finset.sum_mul_sq_le_sq_mul_sq (accepted (periodSize T*k)) (measured w) (meter T k)
  have z (p) (a : amount p = 0) : measured w p = 0 := by rw [measured,a,zero_mul]
  have e : (∑ p ∈ accepted (periodSize T*k), measured w p * meter T k p) =
      adjustedTotal w (periodSize T*k) * 5^k := by
    rw [count_only _ (fun p a => by rw [z p a,zero_mul]),meter_mean d w s,adjustedTotal,
      count_only (measured w) z]
  rw [e,mul_pow,pow_right_comm (5:ℕ)] at c
  calc
    _ = 4 * ((adjustedTotal w (periodSize T*k))^2 * (5^2)^k) := by rw [mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ c
    _ = (4 * (∑ p ∈ accepted (periodSize T*k), (meter T k p)^2)) *
        adjustedSquares w (periodSize T*k) := by
      rw [adjustedSquares]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (meter_budget h)

end Canopy

end Xinghan.Plane
