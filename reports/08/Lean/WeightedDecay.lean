import MarkovRate

/-! Unequal branch lengths via a positive eigenvector transform. -/
open Filter Topology
noncomputable section
namespace Seventh

variable {p q r s L a b : ℝ} {z w : ℂ}

/-- When both signs communicate and there is at least one loop, the two
conditional rows synchronize, even without a non-resonance hypothesis. -/
private theorem sync (X : ℕ → ℂ × ℂ)
    (step : ∀ n, X (n+1) = update p q z w (X n))
    (hP : p < 1) (hQ : q < 1) (hs : 0 < p+q)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Tendsto (fun n => (X n).1 - (X n).2) atTop (𝓝 0) := by
  let E := fun n => energy p q (X n)
  let c := (1-p)*(1-q)*(p+q)
  have hC : 0 < c := mul_pos (mul_pos (sub_pos.mpr hP) (sub_pos.mpr hQ)) hs
  have drop (n : ℕ) : E n - E (n+1) = c * ‖(X n).1 - (X n).2‖^2 := by
    unfold E
    rw [step]
    exact dissipation p q hz hw (X n)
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
private theorem decay (X : ℕ → ℂ × ℂ)
    (step : ∀ n, X (n+1) = update p q z w (X n))
    (hP : p < 1) (hQ : q < 1) (hs : 0 < p+q)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    Tendsto (fun n => (X n).1) atTop (𝓝 0) ∧
    Tendsto (fun n => (X n).2) atTop (𝓝 0) := by
  let D := fun n => (X n).1 - (X n).2
  let a := (q:ℂ)*w - (1-(p:ℂ))*z
  have eq (n : ℕ) : D (n+1) - a*D n = (X n).1 * (z-w) := by
    simp only [D,step,a,update]
    ring
  have hd : Tendsto D atTop (𝓝 0) := sync X step hP hQ hs hz hw
  have h₁ : Tendsto (fun n => (X n).1) atTop (𝓝 0) := by
    have ht := ((hd.comp (tendsto_add_atTop_nat 1)).sub (hd.const_mul a)).div_const (z-w)
    simpa only [Function.comp_def, mul_zero, sub_zero, zero_div, eq,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)] using ht
  refine ⟨h₁, ?_⟩
  simpa only [D,sub_sub_cancel,sub_self] using h₁.sub hd


private def twist (p q r s L a b : ℝ) (z w : ℂ) : ℕ → ℂ × ℂ
  | 0 => (((r/a:ℝ):ℂ)*z, ((s/b:ℝ):ℂ)*w)
  | n+1 => update (r*p/L) (s*q/L) z w (twist p q r s L a b z w n)

private theorem row (hL : 0 < L) (he : r*(p*a+(1-p)*b)=L*a)
    (z x y t : ℂ) :
    (r:ℂ)*z*((p:ℂ)*(t*(a:ℂ)*x) + (1-(p:ℂ))*(t*(b:ℂ)*y)) =
      t*(L:ℂ)*(a:ℂ)*(z*(((r*p/L:ℝ):ℂ)*x+(1-((r*p/L:ℝ):ℂ))*y)) := by
  have e : (r:ℂ)*((p:ℂ)*a+(1-(p:ℂ))*b) = (L:ℂ)*a := by exact_mod_cast he
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp
  linear_combination t*z*y*e

private theorem unwind (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (he : r*(p*a+(1-p)*b)=L*a) (hf : s*((1-q)*a+q*b)=L*b) (z w : ℂ) (n : ℕ) :
    let Y := twist p q r s L a b z w n
    walk p q ((r:ℂ)*z) ((s:ℂ)*w) n =
       ((L:ℂ)^n*(a:ℂ)*Y.1, (L:ℂ)^n*(b:ℂ)*Y.2) := by
  induction n with
  | zero =>
    have h₁ : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h₂ : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only [walk,twist,pow_zero,one_mul,Complex.ofReal_div]
    apply Prod.ext <;> simp only <;> field_simp
  | succ n ih =>
    have hg : s*(q*b+(1-q)*a)=L*b := by rwa [add_comm (q*b)]
    simp only [walk,twist,ih,pow_succ,update]
    apply Prod.ext
    · exact row hL he z _ _ _
    · simp only
      rw [add_comm ((1-(q:ℂ))*_) _, add_comm ((1-((s*q/L:ℝ):ℂ))*_) _]
      exact row hL hg w _ _ _

private def combine (a b : ℝ) (v : ℂ × ℂ) : ℂ := (a:ℂ)*v.1+(b:ℂ)*v.2

private theorem twist_eq (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (he : r*(p*a+(1-p)*b)=L*a) (hf : s*((1-q)*a+q*b)=L*b) (z w : ℂ) (n : ℕ) :
    signal p q ((r:ℂ)*z) ((s:ℂ)*w) n =
      ((L:ℂ)^n/2) * combine a b (twist p q r s L a b z w n) := by
  rw [signal,unwind hL ha hb he hf]
  unfold combine
  ring

private theorem twist_lower {t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : 0 ≤ r*p/L) (h₂ : r*p/L < 1) (h₃ : 0 ≤ s*q/L) (h₄ : s*q/L < 1)
    (hr : t ≤ r/a) (hs : t ≤ s/b) (n : ℕ) :
    (a+b)*t ≤ ‖combine a b (twist p q r s L a b 1 1 n)‖ := by
  let X := twist p q r s L a b 1 1
  have h (k : ℕ) : t ≤ (X k).1.re ∧ t ≤ (X k).2.re := by
    induction k with
    | zero => simpa only [X,twist,mul_one,Complex.ofReal_re] using And.intro hr hs
    | succ k ih =>
      change t ≤ (update (r*p/L) (s*q/L) 1 1 (X k)).1.re ∧
             t ≤ (update (r*p/L) (s*q/L) 1 1 (X k)).2.re
      simp only [update,one_mul,Complex.add_re, ← Complex.ofReal_one,
        ← Complex.ofReal_sub,Complex.re_ofReal_mul]
      constructor
      · have hf := add_le_add (mul_le_mul_of_nonneg_left ih.1 h₁)
          (mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr h₂.le))
        linarith
      · have hf := add_le_add (mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr h₄.le))
          (mul_le_mul_of_nonneg_left ih.2 h₃)
        linarith
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [combine,Complex.add_re,Complex.re_ofReal_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h n).1 ha.le)
    (mul_le_mul_of_nonneg_left (h n).2 hb.le)

/-- A positive right eigenvector of the untwisted length transfer matrix
allows all nonconstant modes to decay even when the branches dilate differently. -/
theorem weighted_decay
    (hp : 0 ≤ p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q < 1) (hs : 0 < p+q)
    (hr : 0 < r) (ht : 0 < s) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (he : r*(p*a+(1-p)*b)=L*a) (hf : s*((1-q)*a+q*b)=L*b)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    Tendsto (fun n => signal p q ((r:ℂ)*z) ((s:ℂ)*w) n / signal p q (r:ℂ) (s:ℂ) n)
      atTop (𝓝 0) := by
  have h₁ : 0 ≤ r*p/L := by positivity
  have h₂ : r*p/L < 1 := by
    rw [div_lt_one hL, ← mul_lt_mul_iff_left₀ ha]
    nlinarith [mul_pos hr (mul_pos (sub_pos.mpr hP) hb)]
  have h₃ : 0 ≤ s*q/L := by positivity
  have h₄ : s*q/L < 1 := by
    rw [div_lt_one hL, ← mul_lt_mul_iff_left₀ hb]
    nlinarith [mul_pos ht (mul_pos (sub_pos.mpr hQ) ha)]
  have h₅ : 0 < r*p/L + s*q/L := by
    rcases lt_or_eq_of_le hp with hp' | hp'
    · exact add_pos_of_pos_of_nonneg (by positivity) h₃
    · have hq' : 0 < q := by linarith
      exact add_pos_of_nonneg_of_pos h₁ (by positivity)
  let U := twist p q r s L a b z w
  let V := twist p q r s L a b 1 1
  let c := (a+b)*min (r/a) (s/b)
  have hc : 0 < c := mul_pos (add_pos ha hb) (lt_min (div_pos hr ha) (div_pos ht hb))
  have lower (n : ℕ) : c ≤ ‖combine a b (V n)‖ :=
    twist_lower ha hb h₁ h₂ h₃ h₄ (min_le_left _ _) (min_le_right _ _) n
  obtain ⟨h₆,h₇⟩ := decay U (fun _ => rfl) h₂ h₄ h₅ hz hw hne
  have h₈ : Tendsto (fun n => combine a b (U n)) atTop (𝓝 0) := by
    simpa only [combine,mul_zero,zero_add] using (h₆.const_mul (a:ℂ)).add (h₇.const_mul (b:ℂ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h₈.norm.eventually_lt_const
    (by rw [norm_zero]; exact mul_pos hε hc : ‖(0:ℂ)‖ < ε*c)] with n hn
  have den := twist_eq hL ha hb he hf 1 1 n
  rw [mul_one,mul_one] at den
  have hln : (L:ℂ)^n/2 ≠ 0 := by
    exact div_ne_zero (pow_ne_zero n (by exact_mod_cast hL.ne')) (by norm_num)
  rw [dist_zero_right,twist_eq hL ha hb he hf,den,mul_div_mul_left _ _ hln,norm_div]
  exact (div_lt_iff₀ (hc.trans_le (lower n))).mpr
    (hn.trans_le (mul_le_mul_of_nonneg_left (lower n) hε.le))

end Seventh
