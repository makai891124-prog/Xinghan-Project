import Mathlib
namespace Xinghan.Eighteen
open Finset
set_option maxHeartbeats 700000

theorem endpoint (x y : ℝ) :
    (1:ℝ)/3 ≤ x^2 + y^2 + (x+y-1)^2 := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (x+2*y-1),sq_nonneg (2*x+y-1)]

theorem six (x y : Fin 6 → ℝ) :
    2 ≤ ∑ i, (x i ^ 2 + y i ^ 2 + (x i + y i - 1)^2) := by
  calc
    (2:ℝ) = ∑ _i : Fin 6, (1:ℝ)/3 := by norm_num
    _ ≤ _ := sum_le_sum fun i _ => endpoint (x i) (y i)

theorem fewer (a k : ℝ) (h : a+k < 18) :
    a*((1:ℝ)/3)^2 + k*(2*((1:ℝ)/3)-1)^2 < 2 := by
  linarith

theorem tied (a k : ℝ) (h : 0 < a+4*k) :
    a*(2*k/(a+4*k))^2 + k*(2*(2*k/(a+4*k))-1)^2 = a*k/(a+4*k) := by
  have hh := h.ne'
  have h1 : 2*(2*k/(a+4*k))-1 = -a/(a+4*k) := by
    rw [← mul_div_assoc,div_sub_one hh]
    congr 1
    ring
  rw [h1,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply (div_eq_div_iff (pow_ne_zero 2 hh) hh).2
  ring

theorem required (a k : ℝ) (h : 0 < a+4*k)
    (ht : ∀ t : ℝ, 2 ≤ a*t^2 + k*(2*t-1)^2) : 8*k ≤ (k-2)*a := by
  have s := ht (2*k/(a+4*k))
  rw [tied a k h,le_div_iff₀ h] at s
  linarith

theorem impossible (a k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) (hb : k ≤ 2)
    (ht : ∀ t : ℝ, 2 ≤ a*t^2 + k*(2*t-1)^2) : False := by
  have r := required a k (by linarith) ht
  nlinarith

theorem dual (cost mass energy : ℝ) (hc : 0 < cost)
    (h : mass^2 ≤ cost * energy) (hm : 2*cost ≤ mass^2) :
    2 ≤ energy := by
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem threshold (a k : ℕ) (h : 8*k ≤ (k-2)*a) (hk : 3 ≤ k)
    (h5 : k ≤ 5) :
    (k=3 → 27 ≤ a+k) ∧ (k=4 → 20 ≤ a+k) ∧ (k=5 → 19 ≤ a+k) := by
  interval_cases k <;> norm_num at * <;> omega


variable {ι : Type} (s : Finset ι)

theorem energy (m f y : ι → ℝ) (hm : ∀ i ∈ s, 0 < m i)
    (h : (∑ i ∈ s, y i * f i)^2 ≥ 2 * ∑ i ∈ s, (y i)^2 / m i)
    (hp : 0 < ∑ i ∈ s, (y i)^2 / m i) :
    2 ≤ ∑ i ∈ s, m i * (f i)^2 := by
  let A := ∑ i ∈ s, (y i)^2 / m i
  let b := ∑ i ∈ s, y i * f i
  have e : 0 ≤ ∑ i ∈ s, (A^2 * (m i * (f i)^2) - (2*A*b) * (y i * f i)
      + b^2 * ((y i)^2 / m i)) := by
    apply sum_nonneg
    intro i hi
    have pos := hm i hi
    have t : 0 ≤ (A*m i*f i-b*y i)^2 / m i := div_nonneg (sq_nonneg _) pos.le
    convert t using 1
    field_simp
    ring
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at e
  change 0 ≤ A^2 * _ - (2*A*b)*b + b^2*A at e
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  change A^2 * 2 ≤ A^2 * _
  change 2*A ≤ b^2 at h
  change 0 < A at hp
  linarith only [e,mul_le_mul_of_nonneg_left h hp.le]

theorem cap (r m l u z : ℝ) (lo : l ≤ m) (hi : m ≤ u) :
    m*r ≤ l*r + (m-l)*z + (u-l)*max (r-z) 0 := by
  rcases le_total z r with t|t
  · rw [max_eq_left (sub_nonneg.mpr t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr t)]
  · rw [max_eq_right (sub_nonpos.mpr t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr t)]

theorem box (r m l u : ι → ℝ) (z : ℝ)
    (lo : ∀ i ∈ s, l i ≤ m i) (hi : ∀ i ∈ s, m i ≤ u i) :
    (∑ i ∈ s, m i*r i) ≤
      (∑ i ∈ s, l i*r i) + ((∑ i ∈ s, m i) - ∑ i ∈ s, l i)*z +
      ∑ i ∈ s, (u i-l i)*max (r i-z) 0 := by
  rw [← sum_sub_distrib,sum_mul,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i k => cap _ _ _ _ _ (lo i k) (hi i k)

end Xinghan.Eighteen

