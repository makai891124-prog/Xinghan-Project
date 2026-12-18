import MarkovCore

/-! Two-state Markov mixing by stationary quadratic dissipation.
The transition matrix can be asymmetric and one diagonal entry may vanish.
No independence between successive multipliers is imposed. -/
open Filter Topology
noncomputable section
namespace Seventh

variable {p q : ℝ} {z w : ℂ}

/-- Stationary mass, not normalized. -/
def energy (p q : ℝ) (x : ℂ × ℂ) : ℝ :=
  (1-q) * ‖x.1‖^2 + (1-p) * ‖x.2‖^2

private theorem convex_square (r : ℝ) (x y : ℂ) :
    ‖(r:ℂ)*x + (1-(r:ℂ))*y‖^2 =
      r*‖x‖^2 + (1-r)*‖y‖^2 - r*(1-r)*‖x-y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

/-- Exact loss, valid even at the boundary of the transition simplex. -/
theorem dissipation (p q : ℝ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x : ℂ × ℂ) :
    energy p q x - energy p q (update p q z w x) =
      (1-p)*(1-q)*(p+q) * ‖x.1 - x.2‖^2 := by
  simp only [energy, update, norm_mul, hz, hw, one_mul]
  rw [add_comm ((1-(q:ℂ))*x.1) _, convex_square, convex_square, norm_sub_rev x.2 x.1]
  ring

/-- When both signs communicate and there is at least one loop, the two
conditional rows synchronize, even without a non-resonance hypothesis. -/
theorem rows_sync (hP : p < 1) (hQ : q < 1) (hs : 0 < p+q)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Tendsto (fun n => (walk p q z w n).1 - (walk p q z w n).2) atTop (𝓝 0) := by
  let X := walk p q z w
  let E := fun n => energy p q (X n)
  let c := (1-p)*(1-q)*(p+q)
  have hC : 0 < c := mul_pos (mul_pos (sub_pos.mpr hP) (sub_pos.mpr hQ)) hs
  have drop (n : ℕ) : E n - E (n+1) = c * ‖(X n).1 - (X n).2‖^2 :=
    dissipation p q hz hw (X n)
  have hm : Antitone E := by
    apply antitone_nat_of_succ_le
    intro n
    rw [← sub_nonneg, drop]
    exact mul_nonneg hC.le (sq_nonneg _)
  have hb : BddBelow (Set.range E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hQ.le) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hP.le) (sq_nonneg _))
  have hl := tendsto_atTop_ciInf hm hb
  have hd : Tendsto (fun n => E n - E (n+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using hl.sub (hl.comp (tendsto_add_atTop_nat 1))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd.eventually_lt_const (mul_pos hC (sq_pos_of_pos hε))] with n hn
  rw [drop, mul_lt_mul_iff_right₀ hC] at hn
  rw [dist_zero_right]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn

/-- Distinct multipliers force the common synchronized value to vanish. -/
theorem walk_decay (hP : p < 1) (hQ : q < 1) (hs : 0 < p+q)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    Tendsto (fun n => (walk p q z w n).1) atTop (𝓝 0) ∧
    Tendsto (fun n => (walk p q z w n).2) atTop (𝓝 0) := by
  let X := walk p q z w
  let D := fun n => (X n).1 - (X n).2
  let a := (q:ℂ)*w - (1-(p:ℂ))*z
  have eq (n : ℕ) : D (n+1) - a*D n = (X n).1 * (z-w) := by
    simp only [D,X,walk,a,update]
    ring
  have hd : Tendsto D atTop (𝓝 0) := rows_sync hP hQ hs hz hw
  have h₁ : Tendsto (fun n => (X n).1) atTop (𝓝 0) := by
    have ht := ((hd.comp (tendsto_add_atTop_nat 1)).sub (hd.const_mul a)).div_const (z-w)
    simpa only [Function.comp_def, mul_zero, sub_zero, zero_div, eq,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)] using ht
  refine ⟨h₁, ?_⟩
  simpa only [D,sub_sub_cancel,sub_self] using h₁.sub hd

theorem signal_decay (_hp : 0 ≤ p) (hP : p < 1) (_hq : 0 ≤ q) (hQ : q < 1)
    (hs : 0 < p+q) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    Tendsto (signal p q z w) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂⟩ := walk_decay hP hQ hs hz hw hne
  unfold signal
  simpa only [zero_add, zero_div] using (h₁.add h₂).div_const 2

end Seventh
