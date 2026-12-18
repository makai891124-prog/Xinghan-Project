import Obstruction
import Spectral

/-!
# An angular price with every even frequency present

A small centered rotational difference of the absolute imaginary part is
nonnegative and supported near the real axis. The real part of each even
character is positive there. This avoids evaluating any Fourier integral.
-/

noncomputable section
open MeasureTheory Filter Topology Fourth
open Mixing (circleProb)
open scoped ComplexConjugate
namespace Sixth
namespace Cusp

private def wave (k : ℕ) (z : Circle) : ℂ := (↑(z⁻¹) : ℂ)^(2*k)

private def mode (k : ℕ) (f : Circle → ℝ) : ℂ :=
  ∫ z, (f z : ℂ) * wave k z ∂circleProb

private lemma wave_cont (k : ℕ) : Continuous (wave k) := by
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  exact (hc.comp continuous_inv).pow _

private lemma mode_integrable (k : ℕ) {f : Circle → ℝ} (hf : Continuous f) :
    Integrable (fun z => (f z : ℂ) * wave k z) circleProb :=
  ((Complex.continuous_ofReal.comp hf).mul (wave_cont k)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma mode_shift (k : ℕ) (f : Circle → ℝ) (w : Circle) :
    mode k (fun z => f (z*w)) = (w : ℂ)^(2*k) * mode k f := by
  unfold mode
  rw [← integral_mul_left_eq_self (μ := circleProb)
    (fun z => (f (z*w) : ℂ) * wave k z) w⁻¹, ← integral_const_mul]
  congr 1
  funext z
  rw [mul_comm w⁻¹, inv_mul_cancel_right]
  simp only [wave, mul_inv, inv_inv, Circle.coe_mul, mul_pow]
  ring

private lemma mode_mix (k : ℕ) {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g)
    (p q : ℝ) : mode k (fun z => p * f z + q * g z) =
    (p : ℂ) * mode k f + (q : ℂ) * mode k g := by
  simp only [mode, Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
  rw [integral_add ((mode_integrable k hf).const_mul (p : ℂ))
    ((mode_integrable k hg).const_mul (q : ℂ)), integral_const_mul, integral_const_mul]

private def cusp (z : Circle) : ℝ := |(z : ℂ).im|

private lemma continuous_cusp : Continuous cusp :=
  (Complex.continuous_im.comp continuous_subtype_val).abs

private lemma wave_axis (k : ℕ) {z : Circle} (hz : cusp z = 0) : wave k z = 1 := by
  have him := abs_eq_zero.mp hz
  have he : (↑(z⁻¹) : ℂ) = (z : ℂ) := by
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp [him]
  rw [wave, pow_mul]
  have hs : (↑(z⁻¹) : ℂ)^2 = 1 := by
    rw [pow_two]
    calc
      _ = (↑(z⁻¹) : ℂ) * (z : ℂ) := congrArg _ he
      _ = 1 := by rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [hs, one_pow]

private lemma near_axis (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, cusp z < δ → 0 < (wave k z).re := by
  let S := {z : Circle | (wave k z).re ≤ 0}
  have hc : IsClosed S := isClosed_le (Complex.continuous_re.comp (wave_cont k)) continuous_const
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hc.isCompact.exists_isMinOn hS continuous_cusp.continuousOn
    have hpos : 0 < cusp u := by
      apply lt_of_le_of_ne (abs_nonneg _)
      intro hh
      change (wave k u).re ≤ 0 at hu
      rw [wave_axis k hh.symm, Complex.one_re] at hu
      exact one_pos.not_ge hu
    exact ⟨_, hpos, fun z hz => lt_of_not_ge (fun h => hz.not_ge (hmin h))⟩
  exact ⟨1,one_pos,fun z _ => lt_of_not_ge (fun h => hS ⟨z,h⟩)⟩

private lemma small_rotation (δ : ℝ) (hδ : 0 < δ) :
    ∃ w : Circle, 1/2 < (w:ℂ).re ∧ 0 < (w:ℂ).im ∧ (w:ℂ).im < δ/2 := by
  have ht := Fifth.first_chord.1
  have hr : Tendsto (fun m : ℕ => (Fifth.dir m : ℂ).re) atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto 1).comp ht
  have hi : Tendsto (fun m : ℕ => (Fifth.dir m : ℂ).im) atTop (𝓝 0) :=
    (Complex.continuous_im.tendsto 1).comp ht
  obtain ⟨m,h₁,h₂⟩ := ((hr.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).and
      (hi.eventually (gt_mem_nhds (half_pos hδ)))).exists
  refine ⟨_, h₁, ?_, h₂⟩
  change 0 < (step m / (‖step m‖:ℂ)).im
  rw [Complex.div_ofReal_im]
  exact div_pos (by simp [step]) (norm_pos_iff.mpr (Fifth.step_ne m))

private lemma abs_eq_twice {x y : ℝ} (h : |y| ≤ |x|) :
    |x+y| + |x-y| = 2 * |x| := by
  rcases le_total 0 x with h₁|h₁
  · rw [abs_of_nonneg h₁] at h ⊢
    rw [abs_of_nonneg (by linarith [(abs_le.mp h).1] : 0 ≤ x+y),
      abs_of_nonneg (by linarith [(abs_le.mp h).2] : 0 ≤ x-y)]
    ring
  rw [abs_of_nonpos h₁] at h ⊢
  rw [abs_of_nonpos (by linarith [(abs_le.mp h).2] : x+y ≤ 0),
    abs_of_nonpos (by linarith [(abs_le.mp h).1] : x-y ≤ 0)]
  ring


private def bump (w z : Circle) : ℝ :=
  (cusp (z*w) + cusp (z*w⁻¹)) - 2 * (w:ℂ).re * cusp z

private lemma bump_cont (w : Circle) : Continuous (bump w) :=
  ((continuous_cusp.comp (continuous_id.mul continuous_const)).add
    (continuous_cusp.comp (continuous_id.mul continuous_const))).sub
    (continuous_const.mul continuous_cusp)

private lemma bump_formula (w z : Circle) (hw : 0 ≤ (w : ℂ).re) :
    bump w z = |(z:ℂ).im * (w:ℂ).re + (z:ℂ).re * (w:ℂ).im| +
      |(z:ℂ).im * (w:ℂ).re - (z:ℂ).re * (w:ℂ).im| -
      2 * |(z:ℂ).im * (w:ℂ).re| := by
  simp only [bump, cusp, Circle.coe_mul, Complex.mul_im, Circle.coe_inv_eq_conj, Complex.conj_re,
    Complex.conj_im, abs_mul, abs_of_nonneg hw]
  rw [add_comm ((z:ℂ).re * (w:ℂ).im), mul_neg, add_comm (-_), ← sub_eq_add_neg]
  ring

private lemma bump_nonneg (w z : Circle) (hw : 0 ≤ (w : ℂ).re) : 0 ≤ bump w z := by
  rw [bump_formula w z hw]
  generalize (z:ℂ).im * (w:ℂ).re = x
  generalize (z:ℂ).re * (w:ℂ).im = y
  have ht := abs_add_le (x+y) (x-y)
  rw [show x+y+(x-y) = 2*x by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  exact sub_nonneg.mpr ht

private lemma bump_zero {w z : Circle} {δ : ℝ}
    (hw : 1/2 < (w:ℂ).re) (hi : 0 < (w:ℂ).im) (hsmall : (w:ℂ).im < δ/2)
    (hz : δ ≤ cusp z) : bump w z = 0 := by
  have hr : 0 ≤ (w:ℂ).re := by linarith
  rw [bump_formula w z hr]
  apply sub_eq_zero.mpr
  apply abs_eq_twice
  rw [abs_mul, abs_mul, abs_of_pos hi, abs_of_nonneg hr]
  have hb := Complex.abs_re_le_norm (z:ℂ)
  rw [Circle.norm_coe] at hb
  calc
    _ ≤ 1 * (w:ℂ).im := mul_le_mul_of_nonneg_right hb hi.le
    _ ≤ δ * (1/2) := by linarith
    _ ≤ _ := mul_le_mul hz hw.le (by norm_num) (abs_nonneg _)

private lemma bump_one (w : Circle) (hi : 0 < (w:ℂ).im) : 0 < bump w 1 := by
  simp [bump,cusp,abs_of_pos hi,hi]

private lemma mode_bump (k : ℕ) (w : Circle) (h : mode k cusp = 0) :
    mode k (bump w) = 0 := by
  have h₁ : Continuous fun z : Circle => cusp (z*w) :=
    continuous_cusp.comp (continuous_id.mul continuous_const)
  have h₂ : Continuous fun z : Circle => cusp (z*w⁻¹) :=
    continuous_cusp.comp (continuous_id.mul continuous_const)
  have hadd : mode k (fun z => cusp (z*w) + cusp (z*w⁻¹)) = 0 := by
    simpa only [one_mul, mode_shift, h, mul_zero, add_zero] using mode_mix k h₁ h₂ 1 1
  have he := mode_mix k (h₁.add h₂) continuous_cusp 1 (-(2 * (w:ℂ).re))
  change mode k ((fun z => cusp (z*w)) + fun z => cusp (z*w⁻¹)) = 0 at hadd
  rw [hadd, h, mul_zero, mul_zero, add_zero] at he
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, Pi.add_apply] at he
  exact he

private lemma mode_cusp (k : ℕ) : mode k cusp ≠ 0 := by
  intro h
  obtain ⟨δ,hd,hδ⟩ := near_axis k
  obtain ⟨w,hw,hi,hs⟩ := small_rotation δ hd
  have hpos : 0 < (mode k (bump w)).re := by
    have he := integral_re (mode_integrable k (bump_cont w))
    rw [RCLike.re_eq_complex_re] at he
    unfold mode
    rw [← he]
    have hc : Continuous (fun z => ((bump w z : ℂ) * wave k z).re) :=
      Complex.continuous_re.comp
        ((Complex.continuous_ofReal.comp (bump_cont w)).mul (wave_cont k))
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    · intro z
      simp only [Pi.zero_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      rcases lt_or_ge (cusp z) δ with hz | hz
      · exact mul_nonneg (bump_nonneg w z (by linarith)) (hδ _ hz).le
      rw [bump_zero hw hi hs hz,zero_mul]
    · simpa [wave] using (bump_one w hi).ne'
  rw [mode_bump k w h,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end Cusp

open Cusp

/-- The two directional weights are unequal, so the quarter-turn cannot cancel
the coefficient coming from the imaginary axis at any even frequency. -/
theorem probe_fourier_ne (k : ℕ) :
    (∫ z : Circle, ((|(z : ℂ).re| + 2 * |(z : ℂ).im| : ℝ) : ℂ) *
      ((↑(z⁻¹) : ℂ)^(2*k)) ∂circleProb) ≠ 0 := by
  let w : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hw : (w:ℂ) = Complex.I := rfl
  have hc : Continuous fun z : Circle => cusp (z*w) :=
    continuous_cusp.comp (continuous_id.mul continuous_const)
  have he := mode_mix k hc continuous_cusp 1 2
  rw [mode_shift,Complex.ofReal_one,Complex.ofReal_ofNat,one_mul,← add_mul] at he
  have hn : (w:ℂ)^(2*k) + 2 ≠ 0 := by
    intro h
    have hh := congrArg norm (eq_neg_of_add_eq_zero_left h)
    simp [norm_pow,Circle.norm_coe] at hh
  have hm := he.trans_ne (mul_ne_zero hn (mode_cusp k))
  simpa only [mode, wave, cusp, Circle.coe_mul, hw, Complex.mul_I_im, one_mul] using hm

end Sixth
