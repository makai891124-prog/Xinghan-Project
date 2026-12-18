import MarkovBoundary

open Filter Topology
noncomputable section
namespace Seventh

private theorem absorbing_step {r s q : ℝ} (h : s*q=r) (z w : ℂ) (n : ℕ) :
    2 * signal 1 q (r*z) (s*w) (n+1) =
    (r : ℂ)*w*(2 * signal 1 q (r*z) (s*w) n) +
    (r*z+(s-2*r)*w)*((r:ℂ)*z)^(n+1) := by
  have hx (j : ℕ) : (walk 1 q ((r:ℂ)*z) (s*w) j).1 = ((r:ℂ)*z)^(j+1) := by
    induction j with
    | zero => simp [walk]
    | succ j ih => simp only [walk,update,Complex.ofReal_one,one_mul,sub_self,zero_mul,add_zero,ih]; ring
  have he : (s:ℂ)*q=r := by exact_mod_cast h
  rw [signal,signal,walk]
  simp only [update,hx,Complex.ofReal_one]
  linear_combination w * ((walk 1 q (r*z) (s*w) n).2-((r:ℂ)*z)^(n+1)) * he

private theorem absorbing_formula {r s q : ℝ} (h : s*q=r) (z w : ℂ) (n : ℕ) :
    (z-w)*(2 * signal 1 q (r*z) (s*w) n) = (r:ℂ)^n *
    (w^n*(z-w)*(r*z+s*w) + (r*z+(s-2*r)*w)*z*(z^n-w^n)) := by
  induction n with
  | zero => simp only [signal,walk,pow_zero]; ring
  | succ n ih =>
    rw [absorbing_step h]
    simp only [pow_succ _ n,mul_pow]
    linear_combination (r:ℂ)*w * ih

private theorem absorbing_mass {r s q : ℝ} (h : s*q=r) (n : ℕ) :
    2 * signal 1 q r s n = (r:ℂ)^n * ((r+s+n*(s-r):ℝ):ℂ) := by
  induction n with
  | zero => simp only [signal,walk,pow_zero]; push_cast; ring
  | succ n ih =>
    have e := absorbing_step h 1 1 n
    simp only [mul_one] at e
    rw [e,ih]
    push_cast
    ring

/-- Positive state absorbing and the negative growth rate exactly offsets its escape. -/
theorem critical_mix {r s q : ℝ} (hr : 0 < r) (hs : r < s) (hc : s*q=r)
    {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (hne : z ≠ w) :
    Tendsto (fun n => signal 1 q (r*z) (s*w) n / signal 1 q r s n) atTop (𝓝 0) := by
  let C := ‖z-w‖*‖(r:ℂ)*z+s*w‖ + ‖(r:ℂ)*z+(s-2*r)*w‖ * 2
  have hd : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let d (n : ℕ) := r+s+n*(s-r)
  have hpos (n : ℕ) : 0 < d n := by
    unfold d
    have := sub_pos.mpr hs
    have := hr.trans hs
    positivity
  have hlim : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
      (sub_pos.mpr hs) : Tendsto (fun n : ℕ => (n:ℝ)*(s-r)) atTop atTop).eventually
      (eventually_ge_atTop m)] with n hn
    dsimp [d] at *
    linarith
  have hlim' : Tendsto (fun n => C/(‖z-w‖ * d n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlim.const_mul_atTop hd)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hlim'.eventually_lt_const he] with n hn
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ hn
  have ha : z-w ≠ 0 := sub_ne_zero.mpr hne
  have hb : (r:ℂ)^n ≠ 0 := pow_ne_zero n (by exact_mod_cast hr.ne')
  rw [← mul_div_mul_left _ _ (show (2:ℂ) ≠ 0 by norm_num),
      ← mul_div_mul_left _ _ ha,absorbing_formula hc,absorbing_mass hc,
      mul_left_comm (z-w) ((r:ℂ)^n),mul_div_mul_left _ _ hb]
  change ‖_ / ((z-w)*((d n:ℝ):ℂ))‖ ≤ _
  rw [norm_div,norm_mul (z-w),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hpos n)]
  apply div_le_div_of_nonneg_right _ (mul_pos hd (hpos n)).le
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow,hw,hz,one_pow,one_mul,mul_one]
  have hs' : ‖z^n-w^n‖ ≤ 2 := by
    refine (norm_sub_le (z^n) (w^n)).trans ?_
    norm_num [norm_pow,hz,hw]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' (norm_nonneg _))

theorem critical_swap {r s p : ℝ} (hs : 0 < s) (hr : s < r) (hc : r*p=s)
    {z w : ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (hne : z ≠ w) :
    Tendsto (fun n => signal p 1 (r*z) (s*w) n / signal p 1 r s n) atTop (𝓝 0) := by
  simp only [swap_signal 1 p]
  exact critical_mix hs hr hc hw hz hne.symm

end Seventh
