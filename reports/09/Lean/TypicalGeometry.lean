import TypicalFeedback
import TriLimit

open Seventh.Path Seventh.Hex Eighth Eighth.Branch Filter Topology Fourth
noncomputable section
namespace Ninth.Typical

private theorem square_gap (a b : ℝ) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(a:ℂ)*z + (b:ℂ)*w‖^2 = (a+b)^2 - a*b*‖z-w‖^2 := by
  calc
    _ = (a+b)*(a*‖z‖^2 + b*‖w‖^2) - a*b*‖z-w‖^2 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    _ = _ := by rw [hz,hw]; ring

variable {p : ℝ} {x y : ℂ}

theorem err_bounds (hp : 0 ≤ p) (hP : p ≤ 1) :
    0 ≤ err p ∧ 0 < 1-err p ∧ (0 < err p ↔ 0 < p ∧ p < 1) := by
  unfold err
  exact ⟨le_min hp (sub_nonneg.mpr hP), by linarith [min_le_left p (1-p),min_le_right p (1-p)],
    by rw [lt_min_iff,sub_pos]⟩

theorem gain_gt (hp : 0 ≤ p) (hP : p ≤ 1) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) :
    1 < gain p x y := by
  obtain ⟨h,g,_⟩ := err_bounds hp hP
  unfold gain
  linarith [mul_le_mul_of_nonneg_left hx.le h,mul_lt_mul_of_pos_left hy g]

theorem base_lt (hp : 0 ≤ p) (hP : p ≤ 1) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) (k : ℕ) :
    ‖tilted p (paid k x) (paid k y) / (gain p x y:ℂ)‖ < 1 ↔
      (0 < p ∧ p < 1) ∧ phase x ^ k ≠ phase y ^ k := by
  have a := zero_lt_one.trans hx
  have b := zero_lt_one.trans hy
  have h := zero_lt_one.trans (gain_gt hp hP hx hy)
  obtain ⟨h₁,h₂,h₃⟩ := err_bounds hp hP
  have e : tilted p (paid k x) (paid k y) =
      (((err p * ‖x‖ : ℝ) : ℂ)*phase x^k + (((1-err p)*‖y‖ : ℝ):ℂ)*phase y^k) := by
    simp [tilted,paid,mul_assoc]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    div_lt_one h,← sq_lt_sq₀ (norm_nonneg _) h.le,e,
    square_gap _ _ _ _ (by rw [norm_pow,phase_norm (norm_pos_iff.mp a),one_pow])
      (by rw [norm_pow,phase_norm (norm_pos_iff.mp b),one_pow]),gain,sub_lt_self_iff,
    ← h₃]
  have d := mul_pos h₂ b
  constructor
  · intro H
    constructor
    · exact lt_of_le_of_ne h₁ (by intro e₁;rw [← e₁] at H;simp at H)
    · intro e₁;rw [e₁] at H;simp at H
  · rintro ⟨u,v⟩
    exact mul_pos (mul_pos (mul_pos u a) d) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr v)))

theorem feedback_modes (hp : 0 ≤ p) (hP : p ≤ 1) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) :
    EvenDies (feedback p hp hP x y hx hy) ↔ (0 < p ∧ p < 1) ∧ Separate x y := by
  have e : EvenDies (feedback p hp hP x y hx hy) ↔
      ∀ k : ℕ, 0 < k → (0 < p ∧ p < 1) ∧ phase x^(2*k) ≠ phase y^(2*k) := by
    simp only [EvenDies,feedback_coeff,tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
      base_lt hp hP hx hy]
  rw [e,← separate_sq]
  simp only [pow_mul]
  exact ⟨fun h => ⟨(h 1 (by decide)).1,fun k hk => (h k hk).2⟩,
    fun ⟨a,h⟩ k hk => ⟨a,h k hk⟩⟩

theorem feedback_limit (hp : 0 ≤ p) (hP : p ≤ 1) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)
    {A : Chart} (kx : Keeps A x) (ky : Keeps A y) {u : Site} (hu : u ≠ 0) :
    AllBinary A u (feedback p hp hP x y hx hy) ↔ (0 < p ∧ p < 1) ∧ Separate x y := by
  have sc : Tendsto (fun n => (feedback p hp hP x y hx hy n).scale) atTop atTop := by
    simp only [feedback_scale]
    exact tendsto_pow_atTop_atTop_of_one_lt (gain_gt hp hP hx hy)
  rw [history_iff hu (feedback_fits _ _ _ _ _ _ _ kx ky) sc,feedback_modes]

theorem feedback_triangle (hp : 0 ≤ p) (hP : p ≤ 1) {u : Site} (hu : u ≠ 0) :
    AllBinary Tri.chart u (feedback p hp hP α γ Tri.long.1 Tri.long.2.2.1) ↔
      0 < p ∧ p < 1 := by
  rw [feedback_limit hp hP Tri.long.1 Tri.long.2.2.1 Tri.keeps_a Tri.keeps_c hu,
    and_iff_left hex_separation.2.1]

end Ninth.Typical
