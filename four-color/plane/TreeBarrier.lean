import TreeLoss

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

variable {u₀ u₁ u₂ : ℕ}

def RawGoal : Prop := ∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧
  (16^m - 4)^k * readsSquares (m*k) < 4 * (readsTotal (m*k))^2

theorem sufficient_ratio (s : RawGoal) : DensityGoal := by
  intro m h
  obtain ⟨k,v,d⟩ := s m h
  have e : (readsTotal (m*k))^2 ≤ (accepted (m*k)).card * readsSquares (m*k) := by
    simpa only [readsTotal,readsSquares,one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one]
      using Finset.sum_mul_sq_le_sq_mul_sq (accepted (m*k)) (fun _ => (1 : ℕ)) amount
  refine ⟨k,v,?_⟩
  by_contra r
  exact (Nat.not_lt_of_le ((Nat.mul_le_mul_left 4 e).trans (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_not_gt r)))) d

theorem six_barrier (h : 0 < k) :
    4 * (readsTotal (6*k))^2 ≤ (16^6 - 4)^k * readsSquares (6*k) := by
  have v : 102380^2 ≤ 25^2 * (16^6 - 4) := by decide
  have y := Nat.pow_le_pow_left v k
  rw [←pow_mul,mul_pow,←pow_mul] at y
  have e := unavoidable_loss (k:=2*k) (by omega)
  rw [←mul_assoc 3 2 k] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 25^(2*k) from Nat.pow_pos (by decide))
  calc
    _ ≤ _ := e
    _ ≤ _ := Nat.mul_le_mul_right _ y
    _ = _ := by rw [mul_assoc,mul_comm (25^(2*k))]; rfl

theorem raw_impossible : ¬ RawGoal := by
  intro s
  obtain ⟨_,k,e⟩ := s 6 (by decide)
  exact (Nat.not_lt_of_le (six_barrier k)) e

end Canopy

end Xinghan.Plane
