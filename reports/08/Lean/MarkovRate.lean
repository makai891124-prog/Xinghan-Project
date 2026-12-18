import MarkovDecay

/-! A two-step quantitative version of the Markov estimate. -/
open Filter Topology
noncomputable section
namespace Seventh

variable {p q : ℝ} {z w : ℂ}

private theorem sq_control {a b d e x : ℂ} {r : ℝ}
    (he : e - a*d = x*b) (h : ‖a‖ ≤ r) :
    ‖b‖^2 * ‖x‖^2 ≤ 2 * (‖e‖^2 + r^2 * ‖d‖^2) := by
  have hs : ‖x*b‖ ≤ ‖e‖ + r * ‖d‖ := by
    rw [← he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [mul_comm, ← mul_pow, ← norm_mul]
  apply (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
  nlinarith [sq_nonneg (‖e‖ - r*‖d‖)]

private theorem phase_bound {r s : ℝ} {a b : ℂ} (hs : 0 ≤ s) (hr : r ≤ 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖(s:ℂ)*a - (1-(r:ℂ))*b‖ ≤ 1+s-r := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,ha,hb,← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hs,
    Real.norm_of_nonneg (sub_nonneg.mpr hr)]
  linarith

theorem pair_estimate (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x : ℂ × ℂ) :
    let y := update p q z w x
    ‖z-w‖^2 * energy p q x ≤ 2 * (2-p-q) *
      (‖y.1-y.2‖^2 + ‖x.1-x.2‖^2) := by
  let y := update p q z w x
  have hx : y.1-y.2 - ((q:ℂ)*w - (1-(p:ℂ))*z) * (x.1-x.2) = x.1 * (z-w) := by
    simp only [y,update]
    ring
  have hy : y.1-y.2 - ((p:ℂ)*z - (1-(q:ℂ))*w) * (x.1-x.2) = x.2 * (z-w) := by
    simp only [y,update]
    ring
  have hi := mul_le_mul_of_nonneg_left (sq_control hx (phase_bound hq hP hw hz))
    (sub_nonneg.mpr hQ)
  have hj := mul_le_mul_of_nonneg_left (sq_control hy (phase_bound hp hQ hz hw))
    (sub_nonneg.mpr hP)
  have he : 0 ≤ 2 * (p+q) * (p-q)^2 * ‖x.1-x.2‖^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hp hq)) (sq_nonneg _))
      (sq_nonneg _)
  change ‖z-w‖^2 * energy p q x ≤ 2 * (2-p-q) * (‖y.1-y.2‖^2 + ‖x.1-x.2‖^2)
  unfold energy
  linear_combination hi + hj + he

/-- A bound independent of the two conditional values. The matrix need
not have a positive diagonal, and the multipliers need not be conjugates. -/
theorem two_step_bound (hp : 0 ≤ p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q < 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x : ℂ × ℂ) :
    energy p q (update p q z w (update p q z w x)) ≤
      (1 - (1-p)*(1-q)*(p+q) * ‖z-w‖^2 / (2*(2-p-q))) * energy p q x := by
  have hd : 0 < 2*(2-p-q) := by linarith
  have hc : 0 ≤ (1-p)*(1-q)*(p+q) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hP.le) (sub_nonneg.mpr hQ.le)) (add_nonneg hp hq)
  have he := mul_le_mul_of_nonneg_left (pair_estimate hp hP.le hq hQ.le hz hw x) hc
  have h₁ := dissipation p q hz hw x
  generalize update p q z w x = y at h₁ he ⊢
  have h₂ := dissipation p q hz hw y
  rw [sub_mul,one_mul,div_mul_eq_mul_div, le_sub_comm, div_le_iff₀ hd]
  linear_combination he - 2*(2-p-q) * h₁ - 2*(2-p-q) * h₂

end Seventh
