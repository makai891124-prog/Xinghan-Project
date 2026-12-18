import Spectral
import Angular
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Diffusive scaling of the Fourier modes

In each experiment the multiplicity and bias are fixed throughout the run.
As the multiplicity grows, the number of steps may grow on its square scale.
This limit includes bounded step counts and deterministic choices.
-/

open Filter Topology
noncomputable section
namespace Fifth

/-- Use the same multiplicity and positive-rotation probability at every step. -/
def constantPlan (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) : Plan :=
  ⟨fun _ => m, fun _ => p, fun _ => hp, fun _ => hq⟩

def fairPlan (m : ℕ) : Plan := constantPlan m (1/2) (by norm_num) (by norm_num)

/-- The logarithm is squeezed between two expressions with the same limit.
Only eventual positivity is required. Early zero factors cause no problem. -/
private lemma variable_exponent {x : ℕ → ℝ} {n : ℕ → ℕ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 1))
    (ha : Tendsto (fun m => (n m : ℝ) * (x m - 1)) atTop (𝓝 a)) :
    Tendsto (fun m => x m ^ n m) atTop (𝓝 (Real.exp a)) := by
  have hp := hx.eventually_const_lt (show (0 : ℝ) < 1 from one_pos)
  have hlow := ha.div hx one_ne_zero
  rw [div_one] at hlow
  have hlog : Tendsto (fun m => Real.log (x m ^ n m)) atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ha ?_ ?_
    · filter_upwards [hp] with m hm
      rw [Real.log_pow, Pi.div_apply, mul_div_assoc, sub_div, div_self hm.ne', one_div]
      exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hm) (by positivity)
    · filter_upwards [hp] with m hm
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hm) (by positivity)
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hp] with m hm
  exact Real.exp_log (pow_pos hm _)

private lemma constant_power (m k n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    ‖coeff (constantPlan m p hp hq) k n‖^2 =
      (‖factor (constantPlan m p hp hq) k 0‖^2)^n := by
  simp only [coeff, factor, constantPlan, Finset.prod_const, Finset.card_range, norm_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private lemma factor_scale (k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * (‖factor (constantPlan m p hp hq) k 0‖^2 - 1))
      atTop (𝓝 (-(4 * p * (1-p) * (k:ℝ)^2))) := by
  have h := (scaled_limit k).const_mul (-(p * (1 - p)))
  rw [show -(p * (1 - p)) * ((k:ℝ) * 2)^2 = -(4 * p * (1-p) * (k:ℝ)^2) by ring] at h
  refine h.congr' ?_
  filter_upwards with m
  rw [← neg_sub 1, ← loss, loss_eq, scaledChord, norm_mul, Complex.norm_natCast, mul_pow]
  simp only [constantPlan]
  ring

/-- At diffusive time τ the power of frequency k retains exactly the fraction
exp(−4 p (1−p) k² τ). A bias can change the phase as well. -/
theorem diffusion (k : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1)
    {n : ℕ → ℕ} {τ : ℝ}
    (ht : Tendsto (fun m : ℕ => (n m : ℝ) / (m:ℝ)^2) atTop (𝓝 τ)) :
    Tendsto (fun m => ‖coeff (constantPlan m p hp hq) k (n m)‖^2)
      atTop (𝓝 (Real.exp (-(4 * p * (1-p) * (k:ℝ)^2 * τ)))) := by
  let x (m : ℕ) := ‖factor (constantPlan m p hp hq) k 0‖^2
  have hs := factor_scale k p hp hq
  have hsq : Tendsto (fun m : ℕ => (m:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop (𝓝 1) := by
    have hh := (hs.div_atTop hsq).add_const 1
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [mul_div_cancel_left₀ _ (by positivity : (m:ℝ)^2 ≠ 0), sub_add_cancel]
  have hn : Tendsto (fun m => (n m : ℝ) * (x m - 1)) atTop
      (𝓝 (-(4 * p * (1-p) * (k:ℝ)^2 * τ))) := by
    have hh := hs.mul ht
    rw [neg_mul] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    change (m:ℝ)^2 * (x m - 1) * ((n m:ℝ) / (m:ℝ)^2) = _
    field_simp
  simp only [constant_power]
  exact variable_exponent hx hn

/-- Equal weights give the decay rate k² for the squared modulus. -/
theorem fair_diffusion (k : ℕ) {n : ℕ → ℕ} {τ : ℝ}
    (ht : Tendsto (fun m : ℕ => (n m : ℝ) / (m:ℝ)^2) atTop (𝓝 τ)) :
    Tendsto (fun m => ‖coeff (fairPlan m) k (n m)‖^2)
      atTop (𝓝 (Real.exp (-((k:ℝ)^2 * τ)))) := by
  have h := diffusion k (1/2) (by norm_num) (by norm_num) ht
  norm_num [fairPlan] at h ⊢
  exact h

/-- One unit of diffusive time means exactly m² generations. -/
theorem quadratic_diffusion (k : ℕ) :
    Tendsto (fun m => ‖coeff (fairPlan m) k (m^2)‖^2)
      atTop (𝓝 (Real.exp (-(k:ℝ)^2))) := by
  have ht : Tendsto (fun m : ℕ => ((m^2:ℕ):ℝ) / (m:ℝ)^2) atTop (𝓝 1) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Nat.cast_pow, div_self (by positivity)]
  simpa only [mul_one] using fair_diffusion k (n := fun m => m^2) ht

private lemma fair_coeff_re (k m n : ℕ) :
    coeff (fairPlan m) k n = ((((dir m : ℂ)^k).re ^ n : ℝ) : ℂ) := by
  have he (j : ℕ) : factor (fairPlan m) k j = (((dir m : ℂ)^k).re : ℂ) := by
    rw [factor, Circle.coe_inv_eq_conj, ← map_pow, Complex.re_eq_add_conj]
    simp only [fairPlan, constantPlan, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  simp only [coeff, he, Finset.prod_const, Finset.card_range, Complex.ofReal_pow]

private lemma sqrt_exp_half (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a/2) := by
  have he : Real.exp a = Real.exp (a/2)^2 := by
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [he, Real.sqrt_sq (Real.exp_pos _).le]

/-- The equal-weight multiplier itself has the heat-flow limit. A fixed
frequency has positive single-step multiplier for all sufficiently large m. -/
theorem fair_amplitude (k : ℕ) {n : ℕ → ℕ} {τ : ℝ}
    (ht : Tendsto (fun m : ℕ => (n m : ℝ) / (m:ℝ)^2) atTop (𝓝 τ)) :
    Tendsto (fun m => coeff (fairPlan m) k (n m))
      atTop (𝓝 (Real.exp (-((k:ℝ)^2 * τ) / 2) : ℂ)) := by
  have hx : Tendsto (fun m => ((dir m : ℂ)^k).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_pow, Complex.one_re] using
      Complex.continuous_re.continuousAt.tendsto.comp (first_chord.1.pow k)
  have ha := (fair_diffusion k ht).sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), sqrt_exp_half] at ha
  refine ha.ofReal.congr' ?_
  filter_upwards [hx.eventually_const_lt one_pos] with m hm
  rw [fair_coeff_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hm.le _)]

/-- Uniform convergence for sine and cosine probes with any amplitude and phase. -/
theorem fair_probe_uniform (k : ℕ) (a : ℂ) {n : ℕ → ℕ} {τ : ℝ}
    (ht : Tendsto (fun m : ℕ => (n m : ℝ) / (m:ℝ)^2) atTop (𝓝 τ)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ z : Circle,
      |avg (fairPlan m) (fun y => (a * (y:ℂ)^k).re) (n m) z -
        (a * (z:ℂ)^k).re * Real.exp (-((k:ℝ)^2 * τ) / 2)| < ε := by
  let c := Real.exp (-((k:ℝ)^2 * τ) / 2)
  have h : Tendsto (fun m => ‖a‖ * ‖coeff (fairPlan m) k (n m) - (c:ℂ)‖) atTop (𝓝 0) := by
    simpa only [c, sub_self, norm_zero, mul_zero] using
      ((fair_amplitude k ht).sub_const (c:ℂ)).norm.const_mul ‖a‖
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  refine ⟨M, fun m hm z => ?_⟩
  rw [avg_mode, ← Complex.re_mul_ofReal, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  exact hM m hm

/-- In particular, the real part of the k-th character decays by exp(−k² τ/2). -/
theorem fair_probe (k : ℕ) (z : Circle) {n : ℕ → ℕ} {τ : ℝ}
    (ht : Tendsto (fun m : ℕ => (n m : ℝ) / (m:ℝ)^2) atTop (𝓝 τ)) :
    Tendsto (fun m => avg (fairPlan m) (fun y => ((y:ℂ)^k).re) (n m) z)
      atTop (𝓝 (((z:ℂ)^k).re * Real.exp (-((k:ℝ)^2 * τ) / 2))) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨M, hM⟩ := fair_probe_uniform k 1 ht ε hε
  exact ⟨M, fun m hm => by simpa only [Real.dist_eq, one_mul] using hM m hm z⟩

end Fifth
