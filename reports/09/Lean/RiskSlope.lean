import RiskThreshold
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Section 25. Strict monotonicity of the threshold on the positive half-line.
The threshold odds have a derivative controlled by a decreasing kernel. -/
open Filter Topology Real
noncomputable section
namespace Ninth.Risk

private def kernel (x : ℝ) := x*exp x / (exp x-1)^2
private def slope (x : ℝ) :=
  exp x*(exp x-1)*(exp x-1-x*(exp x+1)) / ((exp x-1)^2)^2

private theorem kernel_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt kernel (slope x) x := by
  have h0 : 0 < exp x-1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_exp x)).div
    (((Real.hasDerivAt_exp x).sub_const 1).pow 2) (show (exp x-1)^2 ≠ 0 by positivity)
  convert h using 1
  · rfl
  · simp only [slope, Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat]
    ring

private theorem kernel_anti : StrictAntiOn kernel (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun x hx =>
    (kernel_deriv hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : 0 < x := interior_subset hx
  have h1 := exp_pos x
  have h2 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have h3 : exp x - 1 - x*(exp x+1) < 0 := by
    have e := add_one_le_exp (-x)
    rw [exp_neg,← one_div,le_div_iff₀ h1] at e
    linarith
  rw [(kernel_deriv h).deriv,slope]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h1 h2) h3) (by positivity)

def odds (a b t : ℝ) := (exp (a*t)-1)⁻¹ - (exp (b*t)-1)⁻¹

variable {a b t α β : ℝ}

private theorem inv_deriv (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun u => (exp (a*u)-1)⁻¹) (-kernel (a*t)/t) t := by
  have h0 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha ht))
  have h := ((((hasDerivAt_id' t).const_mul a).exp).sub_const 1).inv h0.ne'
  convert h using 1
  unfold kernel
  field_simp

private theorem odds_deriv (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    HasDerivAt (odds a b) (-kernel (a*t)/t - -kernel (b*t)/t) t :=
  (inv_deriv ha ht).sub (inv_deriv (ha.trans hab) ht)

theorem odds_antitone (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (odds a b) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht =>
    (odds_deriv ha hab ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  have h : 0 < t := interior_subset ht
  have h1 := kernel_anti (mul_pos ha h) (mul_pos (ha.trans hab) h)
    (mul_lt_mul_of_pos_right hab h)
  rw [(odds_deriv ha hab h).deriv,sub_neg]
  exact div_lt_div_of_pos_right (neg_lt_neg h1) h

theorem odds_positive (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    0 < odds a b t := by
  have h : 0 < exp (a*t)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ha ht))
  have e := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab ht)
  unfold odds
  rw [sub_pos,← one_div,← one_div]
  exact one_div_lt_one_div_of_lt h (sub_lt_sub_right e 1)

theorem log_order (ha : 1 < α) (hb : 0 < β) (hab : α*β < 1) :
    0 < log α ∧ log α < -log β := by
  refine ⟨log_pos ha,?_⟩
  rw [← log_inv,← one_div]
  exact log_lt_log (zero_lt_one.trans ha) ((lt_div_iff₀ hb).mpr hab)

private theorem frac {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    (1-x*y⁻¹)/(x+y⁻¹-2*x*y⁻¹) = ((x-1)⁻¹-(y-1)⁻¹)/(1+((x-1)⁻¹-(y-1)⁻¹)) := by
  have hy : 1 < y := hx.trans hxy
  have hp := zero_lt_one.trans hy
  have h1 := sub_pos.mpr hx
  have h2 := sub_pos.mpr hy
  have ho := one_div_lt_one_div_of_lt h1 (sub_lt_sub_right hxy 1)
  simp only [one_div] at ho
  have hd : 0 < x+y⁻¹-2*x*y⁻¹ := by
    field_simp
    nlinarith [mul_pos h1 h2]
  rw [div_eq_div_iff hd.ne' (by linarith)]
  field_simp
  ring

private theorem odds_ratio (ha : 0 < a) (hab : a < b) (ht : 0 < t) :
    critical (exp a) (exp (-b)) t = odds a b t/(1+odds a b t) := by
  rw [critical,Real.rpow_def_of_pos (exp_pos a),Real.rpow_def_of_pos (exp_pos (-b)),
    log_exp,log_exp,neg_mul,exp_neg,odds]
  exact frac (one_lt_exp_iff.mpr (mul_pos ha ht))
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab ht))

theorem critical_odds (ha : 1 < α) (hb : 0 < β) (hab : α*β < 1) (ht : 0 < t) :
    critical α β t = odds (log α) (-log β) t / (1+odds (log α) (-log β) t) := by
  obtain ⟨h₁,h₂⟩ := log_order ha hb hab
  simpa only [neg_neg,exp_log hb,exp_log (zero_lt_one.trans ha)] using odds_ratio h₁ h₂ ht

theorem critical_antitone (ha : 1 < α) (hb : 0 < β) (hab : α*β < 1) :
    StrictAntiOn (critical α β) (Set.Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨h₁,h₂⟩ := log_order ha hb hab
  have gx := odds_positive h₁ h₂ hx
  have gy := odds_positive h₁ h₂ hy
  have g := odds_antitone h₁ h₂ hx hy hxy
  rw [critical_odds ha hb hab hx,critical_odds ha hb hab hy,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith


private theorem inv_top (ha : 0 < a) :
    Tendsto (fun t : ℝ => (exp (a*t)-1)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => exp (a*t)) atTop atTop :=
    tendsto_exp_atTop.comp <| (tendsto_const_mul_atTop_iff_pos tendsto_id).mpr ha
  exact (tendsto_atTop_add_const_right _ (-1) h).inv_tendsto_atTop

theorem critical_atTop (ha : 1 < α) (hb : 0 < β) (hab : α*β < 1) :
    Tendsto (critical α β) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := log_order ha hb hab
  have h : Tendsto (odds (log α) (-log β)) atTop (𝓝 0) := by
    have e := (inv_top h₁).sub (inv_top (h₁.trans h₂))
    rw [sub_zero] at e
    exact e
  have e := h.div (h.const_add 1) (by norm_num)
  rw [zero_div] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (critical_odds ha hb hab ht).symm

private theorem scaled_inv (ha : 0 < a) :
    Tendsto (fun t : ℝ => t*(exp (a*t)-1)⁻¹) (𝓝[>] 0) (𝓝 a⁻¹) := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul a).exp).tendsto_slope_zero_right
  simp only [mul_zero,exp_zero,one_mul,mul_one,zero_add,smul_eq_mul] at h
  have e := h.inv₀ ha.ne'
  simpa only [mul_inv_rev,inv_inv,mul_comm] using e

theorem critical_zero (ha : 1 < α) (hb : 0 < β) (hab : α*β < 1) :
    Tendsto (critical α β) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨h₁,h₂⟩ := log_order ha hb hab
  let u := odds (log α) (-log β)
  have h : Tendsto (fun t => t*u t) (𝓝[>] 0) (𝓝 ((log α)⁻¹-(-log β)⁻¹)) := by
    simp only [u,odds,mul_sub]
    exact (scaled_inv h₁).sub (scaled_inv (h₁.trans h₂))
  have h0 := one_div_lt_one_div_of_lt h₁ h₂
  simp only [one_div] at h0
  have hq := (sub_pos.mpr h0).ne'
  have h' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e := h.div (h'.add h) (by rw [zero_add];exact hq)
  rw [zero_add,div_self hq] at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  rw [critical_odds ha hb hab hpos]
  change t*u t/(t+t*u t) = u t/(1+u t)
  rw [show t+t*u t=t*(1+u t) by ring,mul_div_mul_left _ _ hpos.ne']

end Ninth.Risk

