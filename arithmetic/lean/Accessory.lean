import Mathlib

namespace Xinghan.Accessory
open Finset

variable {ι : Type*}

/-- Cauchy with the original density weight, retaining both sums. -/
theorem density_sq (S : Finset ι) (g a b : ι → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    (∑ i ∈ S, g i * a i * b i)^2 ≤
      (∑ i ∈ S, g i * (a i)^2) * ∑ i ∈ S, g i * (b i)^2 := by
  have he (u v : ι → ℝ) :
      (∑ i ∈ S, (Real.sqrt (g i) * u i) * (Real.sqrt (g i) * v i)) =
      ∑ i ∈ S, g i * u i * v i := by
    apply sum_congr rfl
    intro i hi
    have hw := Real.sq_sqrt (hg i hi)
    linear_combination (u i*v i)*hw
  have h := sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (g i) * a i) (fun i => Real.sqrt (g i) * b i)
  simp only [sq] at h
  rw [he a b, he a a, he b b] at h
  simpa only [sq, mul_assoc] using h

/-- A budget on all ordered pairs bounds the total cost of pairwise interference. -/
theorem interference (S : Finset ι) (g l : ι → ℝ) (k : ι → ι → ℝ)
    (C : ℝ) (hc : 0 ≤ C) (hg : ∀ i ∈ S, 0 ≤ g i)
    (h : ∀ i ∈ S, ∀ j ∈ S, |k i j| ≤ C * (g i*l i) * (g j*l j)) :
    (∑ i ∈ S, ∑ j ∈ S, |k i j|) ≤
      C * (∑ i ∈ S, g i) * (∑ i ∈ S, g i * (l i)^2) := by
  have hsq := density_sq S g (fun _ => 1) l hg
  simp only [mul_one, one_pow] at hsq
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, C * (g i*l i) * (g j*l j) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj
    _ = C * (∑ i ∈ S, g i*l i)^2 := by
      rw [sq, ← mul_assoc, mul_sum S (fun i => g i*l i) C, sum_mul]
      simp only [mul_sum]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hc

/-- Evaluation at the unobserved state uses only the available Fourier features. -/
theorem zero_state (S : Finset ι) (y z : ι → ℝ) {p t : ℝ} (hp : 0 ≤ p)
    (budget : p * (∑ i ∈ S, (z i)^2) ≤ t) :
    p * (∑ i ∈ S, z i*y i)^2 ≤ t * (∑ i ∈ S, (y i)^2) := by
  calc
    _ ≤ p * ((∑ i ∈ S, (z i)^2) * ∑ i ∈ S, (y i)^2) :=
      mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq S z y) hp
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right budget (by positivity)

theorem fee_bound (u h : ℝ) (hu : 0 ≤ u) (hh : u ≤ h) (hb : h ≤ 0.128) :
    2.001 / (1 - 2/3 - 0.08 - 1.188*u - 0.0003) *
      (0.90 / 2) * (0.25 - 1.188*h - 0.0003) ≤ 0.90 := by
  have hd : 0 < 1 - 2/3 - 0.08 - 1.188*u - 0.0003 := by linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith

theorem incompatible (M r : ℝ) (hr : 0 < r) (hm : r/2 ≤ M)
    (h : 0.05*M^2 ≤ 0.002*M*r + 0.001*r^2) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) hr.le,
    mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ M by linarith)]

end Xinghan.Accessory
