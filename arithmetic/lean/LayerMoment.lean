import Conjectures.Goldbach.Hpz57mRows

namespace Xinghan.LayerMoment
open Finset
noncomputable section
set_option maxHeartbeats 1200000

theorem offdiag (M R : Finset ℕ) (A : ℕ → ℕ → ℝ) (hd : ∀ i ∈ M, (∑ r ∈ R, A i r ^ 2) ≤ 1)
    (h : ∀ i ∈ M, ∀ j ∈ M.erase i, ∑ r ∈ R, A i r * A j r = 0) (x : ℕ → ℝ) :
    (∑ i ∈ M, (∑ r ∈ R, A i r * x r)^2) ≤ ∑ r ∈ R, x r^2 := by
  have hb := Conjectures.Goldbach.Hpz57mRows M R A x 1 zero_le_one hd
  dsimp only at hb
  have hz : (∑ i ∈ M, ∑ j ∈ M.erase i, (∑ r ∈ R, A i r * A j r)^2) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [h i hi j hj]
    norm_num
  simpa only [hz,Real.sqrt_zero,add_zero,one_mul] using hb

theorem leverage (M R : Finset ℕ) (A : ℕ → ℕ → ℝ) (hd : ∀ i ∈ M, (∑ r ∈ R, A i r ^ 2) ≤ 1)
    (h : ∀ i ∈ M, ∀ j ∈ M.erase i, ∑ r ∈ R, A i r * A j r = 0)
    (x μ : ℕ → ℝ) (j : ℕ)
    (eig : ∀ i ∈ M, ∑ r ∈ R, A i r * x r = (1 - μ i) * A i j)
    (low : ∀ i ∈ M, μ i ≤ 1/2) :
    (∑ i ∈ M, A i j ^2) ≤ 4 * ∑ r ∈ R, x r^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (offdiag M R A hd h x) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [eig i hi,mul_pow,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  nlinarith [low i hi, sq_nonneg (1/2 - μ i)]

theorem cross_charge (R : Finset ℕ) (hits count : ℕ → ℝ) (n k ε : ℝ)
    (hn : 0 < n) (he : 0 ≤ ε)
    (hp : ∀ i ∈ R, 0 < count i)
    (h : ∀ i ∈ R, 0 ≤ hits i ∧ hits i ≤ ε * count i)
    (m : (∑ i ∈ R, hits i) ≤ k*n) :
    (∑ i ∈ R, (hits i)^2 / (n * count i)) ≤ ε*k := by
  calc
    _ ≤ ∑ i ∈ R, ε * hits i / n := by
      refine sum_le_sum fun i hi => ?_
      have ci := hp i hi
      have hi' := mul_le_mul_of_nonneg_left (h i hi).2 (h i hi).1
      field_simp
      nlinarith
    _ ≤ _ := by
      rw [← sum_div,← mul_sum,div_le_iff₀ hn,mul_assoc]
      exact mul_le_mul_of_nonneg_left m he

theorem projected_pos (u α c : ℝ) (hu : 0 ≤ u) (ha : 0 < α) (hc : 0 ≤ c)
    (bound : u^2 ≤ c * (u/α)) : u ≤ c/α := by
  rcases hu.eq_or_lt with h|h
  · subst u
    positivity
  apply le_of_mul_le_mul_left _ h
  convert bound using 1 <;> ring

theorem diff_sq (R : Finset ℕ) (f g : ℕ → ℝ) (c d : ℝ)
    (h : ∑ j ∈ R, f j ^2 ≤ c) (p : ∑ j ∈ R, g j ^2 ≤ d) :
    ∑ j ∈ R, (f j-g j)^2 ≤ 2*c+2*d := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i+g i)]
end
end Xinghan.LayerMoment
