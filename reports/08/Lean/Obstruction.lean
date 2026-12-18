import Schedule
import Mean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The fourth Fourier coefficient detects failure of isotropy

For the taxicab profile a sign argument suffices to prove nonvanishing.
The negative frequency in the integral gives exactly the multiplier of
the positive frequency in the averaging operator, even for unequal weights.
-/

noncomputable section
open MeasureTheory Filter Topology Fourth
open Mixing (circleProb)
namespace Fifth

private def wave (z : Circle) : ℂ := (↑(z⁻¹) : ℂ)^4

private def fourthMode (f : Circle → ℝ) : ℂ :=
  ∫ z, (f z : ℂ) * wave z ∂circleProb

private lemma wave_cont : Continuous wave := by
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact (hc.comp continuous_inv).pow 4

private lemma mode_integrable {f : Circle → ℝ} (hf : Continuous f) :
    Integrable (fun z => (f z : ℂ) * wave z) circleProb :=
  ((Complex.continuous_ofReal.comp hf).mul wave_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma mode_shift (f : Circle → ℝ) (w : Circle) :
    fourthMode (fun z => f (z*w)) = (w : ℂ)^4 * fourthMode f := by
  unfold fourthMode
  rw [← integral_mul_left_eq_self (μ := circleProb)
    (fun z => (f (z*w) : ℂ) * wave z) w⁻¹, ← integral_const_mul]
  congr 1
  funext z
  rw [mul_comm w⁻¹, inv_mul_cancel_right]
  simp only [wave, mul_inv, inv_inv, Circle.coe_mul, mul_pow]
  ring

/-- Constants are invariant under rotation by `dir 2`, whose fourth power is nontrivial. -/
private lemma mode_const (a : ℝ) : fourthMode (fun _ => a) = 0 := by
  let w := dir 2
  have hw : (w : ℂ)^4 ≠ 1 := by
    rw [← Circle.coe_pow, ← Circle.coe_one]
    exact Circle.coe_injective.ne (no_resonance (m := 2) le_rfl (step_ne 2) 2 (by decide))
  by_contra h
  apply hw
  apply mul_right_cancel₀ h
  rw [one_mul, ← mode_shift]

private lemma mode_sub {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g) :
    fourthMode (fun z => f z - g z) = fourthMode f - fourthMode g := by
  simp only [fourthMode, Complex.ofReal_sub, sub_mul]
  exact integral_sub (mode_integrable hf) (mode_integrable hg)

private lemma taxi_continuous : Continuous taxi :=
  (Complex.continuous_re.comp continuous_subtype_val).abs.add
    (Complex.continuous_im.comp continuous_subtype_val).abs

private lemma taxi_sq (z : Circle) :
    taxi z ^ 2 = 1 + 2 * |(z : ℂ).re| * |(z : ℂ).im| := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  rw [taxi, add_sq, sq_abs, sq_abs]
  linarith

/-- The reference direction never degenerates, even on a deterministic schedule. -/
theorem taxi_avg_lower (s : Plan) (n : ℕ) (z : Circle) : 1 ≤ avg s taxi n z := by
  induction n generalizing z with
  | zero =>
    rw [avg]
    have h : 1 ≤ taxi z ^ 2 := by
      rw [taxi_sq]
      exact le_add_of_nonneg_right (by positivity)
    have ht : 0 ≤ taxi z := by unfold taxi; positivity
    nlinarith
  | succ n ih =>
    rw [avg]
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih (z * dir (s.m n))) (s.lo n))
      (mul_le_mul_of_nonneg_left (ih (z * (dir (s.m n))⁻¹)) (sub_nonneg.mpr (s.hi n)))
    linarith

private lemma wave_re (z : Circle) :
    (wave z).re = 1 - 2 * (taxi z ^ 2 - 1)^2 := by
  rw [wave, Circle.coe_inv_eq_conj, ← map_pow, Complex.conj_re, taxi_sq,
      add_sub_cancel_left, mul_pow, mul_pow, sq_abs, sq_abs]
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
  rw [show 4 = 2 + 2 by rfl, pow_add, pow_two, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  linear_combination -((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + 1) * h

/-- The real part changes sign exactly when the profile crosses this level. -/
private def level : ℝ := Real.sqrt (1 + Real.sqrt 2 / 2)

private lemma level_sq : level^2 = 1 + Real.sqrt 2 / 2 :=
  Real.sq_sqrt (by positivity)

private lemma level_gt : 1 < level := by
  have hs : 0 ≤ level := Real.sqrt_nonneg _
  nlinarith [level_sq, Real.sqrt_pos_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma sign_product (z : Circle) : 0 ≤ (level - taxi z) * (wave z).re := by
  let b := Real.sqrt 2 / 2
  have hb : 2*b^2 = 1 := by
    unfold b
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ha : 0 ≤ taxi z^2 - 1 := by
    rw [taxi_sq, add_sub_cancel_left]
    positivity
  have hq : (wave z).re = 2*(level - taxi z)*(level + taxi z)*(b + (taxi z^2 - 1)) := by
    rw [wave_re]
    have hc : level^2 = 1 + b := level_sq
    linear_combination -hb - 2*(b+(taxi z^2-1))*hc
  rw [hq, show (level - taxi z) * (2 * (level - taxi z) *
      (level + taxi z) * (b + (taxi z^2 - 1))) =
      2 * (level - taxi z)^2 * (level + taxi z) * (b + (taxi z^2 - 1)) by ring]
  have hc : 0 < level := zero_lt_one.trans level_gt
  have ht : 0 ≤ taxi z := by unfold taxi; positivity
  have hb' : 0 ≤ b := by unfold b; positivity
  positivity

/-- The integrand for `level - taxi` is strictly positive in real part at the axis.
Full support of Haar measure then gives the strict sign after integration. -/
private lemma taxi_mode_re_neg : (fourthMode taxi).re < 0 := by
  let f (z : Circle) : ℝ := level - taxi z
  have hf : Continuous f := continuous_const.sub taxi_continuous
  have hpos : 0 < (fourthMode f).re := by
    have h := integral_re (mode_integrable hf)
    rw [RCLike.re_eq_complex_re] at h
    unfold fourthMode
    rw [← h]
    have hc : Continuous (fun z => ((f z : ℂ) * wave z).re) :=
      Complex.continuous_re.comp ((Complex.continuous_ofReal.comp hf).mul wave_cont)
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    · intro z
      simp only [Pi.zero_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      exact sign_product z
    · simpa [wave, f, taxi] using (sub_pos.mpr level_gt).ne'
  have he : fourthMode f = -fourthMode taxi := by
    unfold f
    rw [mode_sub (continuous_const (y := level)) taxi_continuous, mode_const, zero_sub]
  simpa only [he, Complex.neg_re, neg_pos] using hpos

private lemma taxi_mode_ne : fourthMode taxi ≠ 0 := by
  intro h
  have hn := taxi_mode_re_neg
  simp [h] at hn

private lemma mode_mix {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p q : ℝ) : fourthMode (fun z => p * f z + q * g z) =
    (p : ℂ) * fourthMode f + (q : ℂ) * fourthMode g := by
  simp only [fourthMode, Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
  rw [integral_add ((mode_integrable hf).const_mul (p : ℂ))
    ((mode_integrable hg).const_mul (q : ℂ)), integral_const_mul, integral_const_mul]

private lemma avg_taxi_cont (s : Plan) (n : ℕ) : Continuous (avg s taxi n) := by
  induction n with
  | zero => exact taxi_continuous
  | succ n ih =>
    have h₁ := ih.comp (continuous_id.mul (continuous_const (y := dir (s.m n))))
    have h₂ := ih.comp (continuous_id.mul (continuous_const (y := (dir (s.m n))⁻¹)))
    exact (continuous_const.mul h₁).add (continuous_const.mul h₂)

private lemma avg_taxi_mode (s : Plan) (n : ℕ) :
    fourthMode (avg s taxi n) = coeff s 4 n * fourthMode taxi := by
  induction n with
  | zero => simp [avg, coeff]
  | succ n ih =>
    have hc := avg_taxi_cont s n
    let w := dir (s.m n)
    have h₁ : Continuous fun z => avg s taxi n (z*w) :=
      hc.comp (continuous_id.mul continuous_const)
    have h₂ : Continuous fun z => avg s taxi n (z*w⁻¹) :=
      hc.comp (continuous_id.mul continuous_const)
    have he := mode_mix h₁ h₂ (s.p n) (1 - s.p n)
    rw [mode_shift, mode_shift, ih, Complex.ofReal_sub, Complex.ofReal_one] at he
    refine he.trans ?_
    unfold coeff
    rw [Finset.prod_range_succ]
    simp only [factor, w]
    ring

private lemma avg_taxi_bound (s : Plan) (n : ℕ) (z : Circle) :
    |avg s taxi n z| ≤ 2 := by
  induction n generalizing z with
  | zero =>
    have hr := Complex.abs_re_le_norm (z : ℂ)
    have hi := Complex.abs_im_le_norm (z : ℂ)
    rw [Circle.norm_coe] at hr hi
    rw [avg, taxi, abs_of_nonneg (by positivity)]
    linarith
  | succ n ih =>
    have hp := s.lo n
    have hq := sub_nonneg.mpr (s.hi n)
    rw [avg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) hp)
      (mul_le_mul_of_nonneg_left (ih _) hq)).trans (by linarith)

/-- If the angular prices lose their dependence on direction at every fixed
point of the circle, the fourth multiplier product must tend to zero. -/
theorem obstruction {s : Plan}
    (h : ∀ z : Circle, Tendsto (fun n => avg s taxi n z - avg s taxi n 1) atTop (𝓝 0)) :
    Dies s 4 := by
  let d (n : ℕ) (z : Circle) := avg s taxi n z - avg s taxi n 1
  have hd (n : ℕ) : Continuous (d n) := (avg_taxi_cont s n).sub continuous_const
  have ht : Tendsto (fun n => fourthMode (d n)) atTop (𝓝 0) := by
    have hi := tendsto_integral_of_dominated_convergence
      (μ := circleProb) (F := fun n z => (d n z : ℂ) * wave z) (f := fun _ => (0 : ℂ))
      (fun _ => (4 : ℝ)) (fun n => (mode_integrable (hd n)).aestronglyMeasurable)
      (integrable_const 4)
    have hb (n : ℕ) (z : Circle) : ‖(d n z : ℂ) * wave z‖ ≤ 4 := by
      simp only [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Circle.norm_coe,
        one_pow, mul_one, d]
      exact (abs_sub _ _).trans
        ((add_le_add (avg_taxi_bound s n z) (avg_taxi_bound s n 1)).trans (by norm_num))
    have hl (z : Circle) : Tendsto (fun n => (d n z : ℂ) * wave z) atTop (𝓝 0) := by
      simpa only [d, Complex.ofReal_zero, zero_mul] using (h z).ofReal.mul_const (wave z)
    simpa only [fourthMode, integral_zero] using
      hi (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hl)
  have hm (n : ℕ) : fourthMode (d n) = coeff s 4 n * fourthMode taxi := by
    unfold d
    rw [mode_sub (avg_taxi_cont s n) (continuous_const (y := avg s taxi n 1)),
      mode_const, sub_zero, avg_taxi_mode]
  unfold Dies
  simpa only [hm, mul_div_cancel_right₀ _ taxi_mode_ne, zero_div] using
    ht.div_const (fourthMode taxi)

end Fifth
