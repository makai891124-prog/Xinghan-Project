import FiftyShare
import Even128
namespace Xinghan.Fifty
open Finset

variable {T A : Type*} [DecidableEq A]

/-- Each label receives the sum of its charges from all tuple positions. -/
def demand (s : Finset T) (prob : T → ℚ) (label : T → Fin 9 → A) (a : A) : ℚ :=
  ∑ t ∈ s, ∑ i, if label t i = a then prob t * (mult i:ℚ) else 0

theorem average (s : Finset T) (labels : Finset A) (prob : T → ℚ)
    (label : T → Fin 9 → A) (f count : A → ℚ) (rate : ℚ) (h : 0 ≤ rate)
    (hp : ∀ t ∈ s, 0 ≤ prob t)
    (cover : ∀ t ∈ s, ∀ i, label t i ∈ labels)
    (eq : ∀ t ∈ s, ∑ i, coeff i * f (label t i) = 2)
    (cap : ∀ a ∈ labels, rate*demand s prob label a ≤ count a) :
    rate * (∑ t ∈ s, prob t) * 2 ≤ ∑ a ∈ labels, count a * f a ^ 2 := by
  have k (t : T) (ht : t ∈ s) :
      2 ≤ ∑ i, (mult i:ℚ) * f (label t i)^2 := by
    have g := sum_le_sum (s := univ) (fun i _ => scalar i (f (label t i)))
    simp only [sum_sub_distrib,mul_assoc,← mul_sum,eq t ht,← sum_div,← Nat.cast_sum,size] at g
    norm_num at g
    exact g
  apply le_trans _ (sum_le_sum (s:=labels) (fun a ha =>
    mul_le_mul_of_nonneg_right (cap a ha) (sq_nonneg (f a))))
  simp only [demand,mul_sum,sum_mul]
  rw [sum_comm (s:=labels)]
  apply sum_le_sum
  intro t ht
  rw [sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (k t ht) (mul_nonneg h (hp t ht))) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  simp [ite_mul,mul_ite,cover t ht i,mul_assoc]

end Xinghan.Fifty

namespace Xinghan.EvenFaces
open Finset
variable {T A : Type*} [DecidableEq A]
/-- Each label receives the sum of its charges from all tuple positions. -/
def demand (s : Finset T) (prob : T → ℚ) (label : T → Fin 11 → A) (a : A) : ℚ :=
  ∑ t ∈ s, ∑ i, if label t i = a then prob t * (mult i:ℚ) else 0

theorem average (s : Finset T) (labels : Finset A) (prob : T → ℚ)
    (label : T → Fin 11 → A) (f count : A → ℚ) (rate : ℚ) (h : 0 ≤ rate)
    (hp : ∀ t ∈ s, 0 ≤ prob t)
    (cover : ∀ t ∈ s, ∀ i, label t i ∈ labels)
    (eq : ∀ t ∈ s, ∑ i, coeff i * f (label t i) = 2)
    (cap : ∀ a ∈ labels, rate*demand s prob label a ≤ count a) :
    rate * (∑ t ∈ s, prob t) * 2 ≤ ∑ a ∈ labels, count a * f a ^ 2 := by
  have k (t : T) (ht : t ∈ s) :
      2 ≤ ∑ i, (mult i:ℚ) * f (label t i)^2 := by
    have g := sum_le_sum (s := univ) (fun i _ => scalar i (f (label t i)))
    simp only [sum_sub_distrib,mul_assoc,← mul_sum,eq t ht,← sum_div,← Nat.cast_sum,size] at g
    norm_num at g
    exact g
  apply le_trans _ (sum_le_sum (s:=labels) (fun a ha =>
    mul_le_mul_of_nonneg_right (cap a ha) (sq_nonneg (f a))))
  simp only [demand,mul_sum,sum_mul]
  rw [sum_comm (s:=labels)]
  apply sum_le_sum
  intro t ht
  rw [sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (k t ht) (mul_nonneg h (hp t ht))) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  simp [ite_mul,mul_ite,cover t ht i,mul_assoc]

end Xinghan.EvenFaces
