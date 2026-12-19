import Mathlib

namespace Xinghan.Tilt
open Real

theorem half_sinh : 2 * Real.sinh (1/2) ≤ (1.043 : ℝ) := by
  have h₂ : Real.exp (1/2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have h₁ : Real.exp (1/2) < 1.649 := by
    nlinarith [Real.exp_one_lt_d9]
  have h₀ : 0.606 ≤ (Real.exp (1/2))⁻¹ := by
    rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
    linarith
  rw [Real.sinh_eq, Real.exp_neg]
  linarith

theorem convex_half (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    2 * Real.sinh (v/2) ≤ 1.043 * v := by
  have hc : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    apply convexOn_of_deriv2_nonneg' (convex_Ici 0)
      Real.differentiable_sinh.differentiableOn
    · rw [Real.deriv_sinh]
      exact Real.differentiable_cosh.differentiableOn
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_one, Real.deriv_sinh, Real.deriv_cosh]
    simpa using (Real.sinh_le_sinh.mpr (show 0 ≤ x from hx))
  have h := hc.2 (show (0:ℝ) ∈ Set.Ici 0 from by norm_num)
    (show (1/2:ℝ) ∈ Set.Ici 0 from by norm_num) (sub_nonneg.mpr hv') hv
    (show (1-v)+v = 1 from by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [show v * (1/2) = v/2 from by ring] at h
  linarith [mul_le_mul_of_nonneg_right half_sinh hv]

theorem exp_slope (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Real.exp v - 1 ≤ 1.72*v := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr hv') hv (show (1-v)+v = 1 from by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le hv]

theorem exp_secant (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (Real.exp v - 1)^2 ≤ 1.09 * v^2 * Real.exp v := by
  have hid : Real.exp v - 1 = 2 * Real.sinh (v/2) * Real.exp (v/2) := by
    rw [Real.sinh_eq, Real.exp_neg]
    have h := Real.exp_pos (v/2)
    conv => lhs; rw [show v = v/2 + v/2 by ring, Real.exp_add]
    field_simp
  have hm : Real.exp v - 1 ≤ 1.043 * v * Real.exp (v/2) :=
    hid.le.trans (mul_le_mul_of_nonneg_right (convex_half v hv hv') (Real.exp_pos _).le)
  have hn : 0 ≤ Real.exp v - 1 := sub_nonneg.mpr (Real.one_le_exp hv)
  have hs := pow_le_pow_left₀ hn hm 2
  have h₂ : Real.exp (v/2)^2 = Real.exp v := by
    rw [sq, ← Real.exp_add, show v/2 + v/2 = v by ring]
  rw [mul_pow, h₂] at hs
  apply hs.trans
  gcongr
  nlinarith [sq_nonneg v]

theorem exp_mix (v a b : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (Real.exp v - 1) * (a+b)^2 ≤
      16 * v * a^2 + (Real.exp (1.08*v) - 1) * b^2 := by
  rcases hv.eq_or_lt with he | hp
  · simp [← he]
  have h₁ := mul_le_mul_of_nonneg_right (exp_slope v hv hv') (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right (exp_secant v hv hv') (sq_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (0.08*v))
    (show 0 ≤ Real.exp v * b^2 by positivity)
  rw [← mul_assoc (Real.exp (0.08*v)), ← Real.exp_add, show 0.08*v + v = 1.08*v by ring] at h₃
  have h₄ : 2 * (Real.exp v-1) * a*b ≤ 14*v*a^2 + 0.08*v*Real.exp v*b^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂, sq_nonneg (14*v*a-(Real.exp v-1)*b),
      show 0 ≤ v^2*Real.exp v*b^2 by positivity]
  linarith only [h₁,h₃,h₄, show 0 ≤ v*a^2 by positivity]

/-- Diagonal majorant for the tilted Bernoulli quadratic form in the
orthonormal basis of constants and centered coordinates. -/
theorem bernoulli (v g a b : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) :
    a^2 + b^2 + (Real.exp v - 1) * (√g * a + √(1-g) * b)^2 ≤
      (1+16*g*v) * (a^2 + Real.exp (1.08*v) * b^2) := by
  have h := exp_mix v (√g*a) (√(1-g)*b) hv hv'
  rw [mul_pow, mul_pow (√(1-g)), Real.sq_sqrt hg, Real.sq_sqrt (sub_nonneg.mpr hg')] at h
  have hi : 0 ≤ Real.exp (1.08*v)-1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  linarith only [h, show 0 ≤ (Real.exp (1.08*v)-1)*g*b^2 by positivity,
    show 0 ≤ g*v*Real.exp (1.08*v)*b^2 by positivity]

end Xinghan.Tilt
