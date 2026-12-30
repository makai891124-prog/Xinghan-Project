import TreeTuned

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

lemma small_prices (d : 1 ≤ D) :
    coins D lowBlock = 4 * unitSize D ^ 3 ∧ coins D highBlock = 4 * unitSize D ^ 3 := by
  have v : deg tripleL ≤ D+1 := by change 2 ≤ _; omega
  exact ⟨coin_pair (T:=tripleL) (U:=tripleR) rfl v,coin_pair (T:=tripleL) (U:=tripleL) rfl v⟩

lemma probe_loss (d : 1 ≤ D) :
    (∑ p ∈ pool D 3, coins D p * tariff (6^2) (3^2) (5^2) p) ≤
    102380 * unitSize D ^ 3 := by
  have h := pool_bound D 3
  rw [bank,sum_triple d, (small_prices d).1,(small_prices d).2,mul_pow] at h
  rw [price_triple d,(small_prices d).1,(small_prices d).2]
  norm_num at h ⊢
  omega

lemma repeated_cost (D k : ℕ) (r : Stamp → ℕ) :
    (∑ p ∈ pool D (3*k), coins D p * bill r k p) =
      (∑ p ∈ pool D 3, coins D p * r p)^k := by
  induction k with
  | zero => simp [pool,bill,coins,price]
  | succ k i =>
    rw [unroll,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have e : (∑ q ∈ pool D (3*k), coins D (p ++ q) * bill r k q) =
        coins D p * (∑ p ∈ pool D 3, coins D p * r p)^k := by
      rw [←i,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [coins_join,mul_assoc]
    rw [e]
    ring

lemma stored_cost (d : 1 ≤ D) (k : ℕ) :
    (∑ p ∈ pool D (3*k), coins D p * (probe k p)^2) ≤
    102380^k * unitSize D ^ (3*k) := by
  simp only [probe,bill_square]
  rw [repeated_cost,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (probe_loss d) k

end Canopy

end Xinghan.Plane
