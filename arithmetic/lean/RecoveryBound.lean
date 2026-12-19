import Mathlib
namespace Xinghan.RecoveryBound
open Finset
set_option maxHeartbeats 650000
variable {ι : Type*}

theorem weighted (s : Finset ι) (p f g : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * (f i*g i))^2 ≤
      (∑ i ∈ s, p i * (f i)^2) * (∑ i ∈ s, p i * (g i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i)*f i)
    (fun i => Real.sqrt (p i)*g i)
  have hh (v : ι → ℝ) : ∑ i ∈ s, (Real.sqrt (p i)*v i)^2 =
      ∑ i ∈ s, p i * v i ^ 2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hp i hi)]
  rw [hh f,hh g] at h
  rw [← show (∑ i ∈ s, Real.sqrt (p i)*f i*(Real.sqrt (p i)*g i)) =
    ∑ i ∈ s, p i*(f i*g i) by
      apply sum_congr rfl
      intro i hi
      rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (hp i hi)]]
  exact h

theorem tail (s : Finset ι) (p k : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * k i^2)^2 ≤ (∑ i ∈ s, p i) * (∑ i ∈ s, p i * k i^4) := by
  have h := weighted s p (fun _ => 1) (fun i => k i^2) hp
  simpa only [one_pow,one_mul,mul_one,← pow_mul] using h

theorem repair (a b V G J D : ℝ) (one : a + b = 1)
    (hg : a^2 ≤ V*G) (hb : b^2 ≤ V*J) (hD : 0 < D) :
    1 ≤ V * ((1+D)*G + (1+1/D)*J) := by
  have p : 0 ≤ 1+1/D := by positivity
  have t := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+D by linarith)
  have u := mul_le_mul_of_nonneg_left hb p
  have z : (a+b)^2 ≤ (1+D)*a^2 + (1+1/D)*b^2 := by
    field_simp
    nlinarith [sq_nonneg (D*a-b)]
  rw [one,one_pow] at z
  linarith only [z,t,u]

theorem restricted (s t : Finset ι) (p f k : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h : (∑ i ∈ s, p i * (f i*k i)) + (∑ i ∈ t, p i * (f i*k i)) = 1)
    {G C J D : ℝ} (hD : 0 < D)
    (hG : ∑ i ∈ s, p i*k i^2 ≤ G)
    (hJ : ∑ i ∈ t, p i*k i^2 ≤ J)
    (hC : ∑ i ∈ t, p i*f i^2 ≤ C*(∑ i ∈ s, p i*f i^2)) :
    1 ≤ (∑ i ∈ s, p i*f i^2) * ((1+D)*G + (1+1/D)*(C*J)) := by
  have hn (u : Finset ι) (v : ι → ℝ) : 0 ≤ ∑ i ∈ u, p i * (v i)^2 :=
    sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  apply repair _ _ _ _ _ D h _ _ hD
  · exact (weighted s p f k (fun i _ => hp i)).trans
      (mul_le_mul_of_nonneg_left hG (hn s f))
  · rw [← mul_assoc, mul_comm _ C]
    exact (weighted t p f k (fun i _ => hp i)).trans
      (mul_le_mul hC hJ (hn t k) ((hn t f).trans hC))

theorem midpoint (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, (f i - g i)^2 =
      2*(∑ i ∈ s, f i^2) + 2*(∑ i ∈ s, g i^2)
      - 4*(∑ i ∈ s, ((f i + g i)/2)^2) := by
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem clip_midpoint (x y : ℝ) :
    min 1 |(x+y)/2| ≤ min 1 |x| + min 1 |y| := by
  have h1 := min_le_left (1:ℝ) |(x+y)/2|
  have h2 := min_le_right (1:ℝ) |(x+y)/2|
  have ht : |(x+y)/2| ≤ (|x|+|y|)/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le x y) (by norm_num)
  have k : min 1 |(x+y)/2| ≤ (|x| + |y|)/2 :=
    h2.trans ht
  have h := abs_nonneg x
  have g := abs_nonneg y
  by_cases a : 1 ≤ |x|
  · rw [min_eq_left a]
    linarith [le_min zero_le_one g]
  by_cases b : 1 ≤ |y|
  · rw [min_eq_left b]
    linarith [le_min zero_le_one h]
  rw [min_eq_right (le_of_not_ge a), min_eq_right (le_of_not_ge b)]
  linarith

end Xinghan.RecoveryBound

