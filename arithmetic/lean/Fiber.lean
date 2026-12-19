import Mathlib

namespace Xinghan.Fiber
open Finset

variable {ι κ : Type*}

theorem schur_step (d c u v : ℝ) (hd : c < d) :
    c * v^2 - u^2/(d-c) ≤ d * v^2 + 2*u*v := by
  have h : 0 < d-c := sub_pos.mpr hd
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h]
  linarith only [sq_nonneg ((d-c)*v+u)]

theorem block_cost (S : Finset ι) (u v : ι → ℝ) (d c : ℝ) (hd : c < d)
    (q : ℝ) (hq : d * (∑ i ∈ S, v i ^ 2) ≤ q) :
    c * (∑ i ∈ S, v i ^ 2) - (∑ i ∈ S, u i ^ 2)/(d-c) ≤
      q + 2 * ∑ i ∈ S, u i * v i := by
  have h := sum_le_sum (s := S) fun i _ => schur_step d c (u i) (v i) hd
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div, mul_assoc] at h
  linarith only [h,hq]

theorem centered_charge (a x y m d z : ℝ) (hm : 0 ≤ m) (hd : d*m ≤ 1)
    (hu : x^2 ≤ m*z) (hv : d*(x-y)^2 ≤ (1-d*m)*(a-z)) :
    (x-m*d*y)^2 ≤ m*(1-d*m)*(a-d*y^2) := by
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left hv hm]

theorem project_cost (A : Finset ι) (S : Finset κ)
    (P : ι → ι → ℝ) (C : ι → κ → ℝ)
    (contract : ∀ x : ι → ℝ,
      ∑ i ∈ A, ∑ j ∈ A, P i j * (x i * x j) ≤ ∑ i ∈ A, (x i)^2) :
    (∑ i ∈ A, ∑ j ∈ A, P i j * (∑ r ∈ S, C i r*C j r)) ≤
      ∑ i ∈ A, ∑ r ∈ S, (C i r)^2 := by
  have h := sum_le_sum (s := S) fun r _ => contract (fun i => C i r)
  rw [sum_comm, sum_comm (s := S)] at h
  apply le_trans _ h
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum]
  exact sum_comm

theorem small_table (u : ℝ) (hu : u ≤ 0.0001) :
    3 - 0.692 * 1.733 - 0.0021 - 1.793 -
      6.5^2*u/(1-11.02*u-0.0001) > 3 * (0.0001:ℝ) := by
  have hd : 0 < 1-11.02*u-0.0001 := by linarith
  rw [gt_iff_lt, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
  linarith

theorem broad_table (u : ℝ) (hu : u ≤ 0.001) :
    50 - 1.45 * 7.072 - 30 -
      62^2*u/(1-115*u-0.0001) > 50 * (0.0001:ℝ) := by
  have hd : 0 < 1-115*u-0.0001 := by linarith
  rw [gt_iff_lt, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
  linarith

end Xinghan.Fiber
