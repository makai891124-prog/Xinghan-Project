import MixedOutside

namespace Xinghan.Mixed
open Finset

variable {ι : Type*} {D : Finset ι} {A : ι → ι → ℝ} {g : ι → ℝ}
    {δ K q : ℝ}

/-- Weighted row errors bound deviations even for unbounded coefficients. -/
theorem gram_error (v : ι → ℝ) (hs : ∀ i j, A i j = A j i)
    (hrow : ∀ i ∈ D, ∑ j ∈ D, |A i j| ≤ δ * g i)
    (hδ : 0 ≤ δ) (hnorm : ∑ i ∈ D, g i * (v i)^2 ≤ K * q) :
    |∑ i ∈ D, ∑ j ∈ D, A i j * v i * v j| ≤ δ * K * q := by
  let T : ι → ι → ℝ := fun i j => |A i j| * (v i)^2
  have ht : ∑ i ∈ D, ∑ j ∈ D, T i j ≤ δ * K * q := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hnorm hδ)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    simp only [T, ← sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have htr : ∑ i ∈ D, ∑ j ∈ D, T j i ≤ δ * K * q := by
    rw [sum_comm]
    exact ht
  calc
    _ ≤ ∑ i ∈ D, |∑ j ∈ D, A i j * v i * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ D, ∑ j ∈ D, (T i j + T j i) / 2 := by
      refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) ?_
      refine sum_le_sum fun j _ => ?_
      simp only [abs_mul, T]
      rw [hs j i]
      have h : 2 * |v i| * |v j| ≤ (v i)^2 + (v j)^2 := by
        nlinarith only [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
      linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (A i j))]
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      linarith only [ht,htr]

/-- A spare orthogonal test gives a lower bound after discarding every empty row.
The input bounds are the two applications of the Gram comparison. -/
theorem gram_active {α : Type*} {R : Finset α} (T : Finset α)
    (F V : α → ℝ) {θ H X : ℝ}
    (hX : 0 ≤ X) (hq : 0 ≤ q) (hh : 0 ≤ H)
    (htheta : θ ≤ 1/4) (hsmall : 8 * θ ≤ H*q)
    (hempty : ∀ p ∈ R, p ∉ T → F p = V p)
    (hlo : X * ((1-θ)*q) ≤ ∑ p ∈ R, (F p)^2)
    (hhi : ∑ p ∈ R, (V p)^2 ≤ X * ((1+θ)*q/(1+H*q))) :
    X * (q * (H*q) / (2*(1+H*q))) ≤ ∑ p ∈ T, (F p)^2 := by
  classical
  have hf : (∑ p ∈ R, (F p)^2) - ∑ p ∈ R, (V p)^2 ≤ ∑ p ∈ T, (F p)^2 := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ p ∈ R, if p ∈ T then (F p)^2 else 0 := by
        refine sum_le_sum fun p hp => ?_
        split_ifs with h
        · exact sub_le_self _ (sq_nonneg _)
        · rw [hempty p hp h,sub_self]
      _ ≤ _ := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg
          (fun p hp => (mem_filter.mp hp).2) (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (le_trans (sub_le_sub hlo hhi) hf)
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hX
  have hd : 0 < 1 + H*q := by positivity
  have hx : 4 * θ * (H*q) ≤ H*q := by
    have := mul_le_mul_of_nonneg_right htheta (mul_nonneg hh hq)
    linarith only [this]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx hq, mul_le_mul_of_nonneg_left hsmall hq]

end Xinghan.Mixed
