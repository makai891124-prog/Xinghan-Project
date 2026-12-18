import MarkovBoundary

/-! Real mass, common frequencies and the alternating obstruction for weighted signals. -/

open Filter Topology Seventh
noncomputable section
namespace Eighth

def Good (p q r s : ℝ) : Prop :=
  (p < 1 ∧ q < 1 ∧ 0 < p+q) ∨ (p=1 ∧ q<1 ∧ s*q=r) ∨ (q=1 ∧ p<1 ∧ r*p=s)

def PaidModes (p q r s : ℝ) (z w : ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun n => signal p q ((r:ℂ)*z^k) ((s:ℂ)*w^k) n /
    signal p q (r:ℂ) (s:ℂ) n) atTop (𝓝 0)

variable {p q r s : ℝ} {z w : ℂ}

private theorem blend_pos (hp : 0 ≤ p) (hP : p ≤ 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : 0 < p*a+(1-p)*b := by
  rcases hp.eq_or_lt with h | h
  · simp [← h,hb]
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hP) hb.le)

private theorem blend_le (hp : 0 ≤ p) (hP : p ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    p*a+(1-p)*b ≤ a+b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hP) ha.le, mul_nonneg hp hb.le]

private theorem rows_pos (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ walk p q r s n = ((a:ℂ),(b:ℂ)) := by
  induction n with
  | zero => exact ⟨r,s,hr,hs,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    refine ⟨r*(p*a+(1-p)*b),s*(q*b+(1-q)*a),mul_pos hr (blend_pos hp hP ha hb),
      mul_pos hs (blend_pos hq hQ hb ha),?_⟩
    rw [walk,h]
    simp only [update]
    push_cast
    congr 1
    ring

theorem signal_ne_zero (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (n : ℕ) : signal p q r s n ≠ 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := rows_pos hp hP hq hQ hr hs n
  rw [signal,h]
  change ((a:ℂ)+b) / 2 ≠ 0
  rw [← Complex.ofReal_add]
  exact div_ne_zero (by exact_mod_cast (add_pos ha hb).ne') (by norm_num)

theorem signal_growth_le (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    ‖signal p q r s (n+1)‖ ≤ (r+s) * ‖signal p q r s n‖ := by
  obtain ⟨a,b,ha,hb,h⟩ := rows_pos hp hP hq hQ hr hs n
  have hle₁ := mul_le_mul_of_nonneg_left (blend_le hp hP ha hb) hr.le
  have hle₂ := mul_le_mul_of_nonneg_left (blend_le hq hQ hb ha) hs.le
  have hnn := add_pos (mul_pos hr (blend_pos hp hP ha hb))
    (mul_pos hs (blend_pos hq hQ hb ha))
  have e : signal p q r s (n+1) = (((r*(p*a+(1-p)*b)+s*(q*b+(1-q)*a))/2:ℝ):ℂ) := by
    rw [signal,walk,h]
    simp only [update]
    push_cast
    ring
  have f : signal p q r s n = (((a+b)/2:ℝ):ℂ) := by
    rw [signal,h]
    push_cast
    rfl
  rw [e,f,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (half_pos hnn),abs_of_pos (half_pos (add_pos ha hb))]
  linarith

private theorem common_factor (p q : ℝ) (a b u : ℂ) (n : ℕ) :
    signal p q (a*u) (b*u) n = u^(n+1)*signal p q a b n := by
  have hw (j : ℕ) : walk p q (a*u) (b*u) j =
      (u^(j+1)*(walk p q a b j).1,u^(j+1)*(walk p q a b j).2) := by
    induction j with
    | zero => simp [walk,mul_comm]
    | succ j ih =>
      rw [walk,ih,walk,pow_succ u (j+1)]
      simp only [update]
      congr 1 <;> ring
  rw [signal,hw,signal]
  simp only
  ring

theorem paid_separate (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hz : ‖z‖=1) (h : PaidModes p q r s z w)
    (k : ℕ) (hk : 0 < k) : z^k ≠ w^k := by
  intro e
  have hh := h k hk
  rw [← e] at hh
  have ht : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    have he (n : ℕ) := signal_ne_zero hp hP hq hQ hr hs n
    simpa only [common_factor,mul_div_cancel_right₀ _ (he _),norm_pow,hz,one_pow,norm_zero]
      using hh.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem paid_no_alternation (hr : 0 < r) (hs : 0 < s) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ¬ PaidModes 0 0 r s z w := by
  intro h
  have hd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have hn (a b : ℂ) (n : ℕ) : signal 0 0 a b (2*n+1) = (a*b)^(n+1) := by
    rw [signal,alternating_pair]
    simp only
    ring
  have he (n : ℕ) :
      ‖signal 0 0 ((r:ℂ)*z) ((s:ℂ)*w) (2*n+1) / signal 0 0 r s (2*n+1)‖ = 1 := by
    rw [hn,hn,show (r:ℂ)*z*(s*w) = z*w*(r*s) by ring,mul_pow,mul_div_cancel_right₀,
        norm_pow,norm_mul,hz,hw,one_mul,one_pow]
    exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hr.ne') (by exact_mod_cast hs.ne'))
  have hh : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,pow_one,he,norm_zero] using ((h 1 one_pos).comp hd).norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

end Eighth
