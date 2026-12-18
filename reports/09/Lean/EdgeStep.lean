import EdgeBase
open Filter Topology Seventh
noncomputable section
namespace Eighth

/-- With an absorbing first row, consecutive signals separate two pure powers. -/
theorem edge_residues (q : ℝ) (A B : ℂ) (n : ℕ) :
    2 * (signal 1 q A B (n+1) - (B*q)*signal 1 q A B n) =
      (A+B-2*(B*q)) * A^(n+1) ∧
    2 * (signal 1 q A B (n+1) - A*signal 1 q A B n) =
      (B-A) * (B*q)^(n+1) := by
  have left (j : ℕ) : 2 * (signal 1 q A B (j+1) - (B*q)*signal 1 q A B j) =
      (A+B-2*(B*q)) * A^(j+1) := by
    have hx (i : ℕ) : (walk 1 q A B i).1 = A^(i+1) := by
      induction i with
      | zero => simp [walk]
      | succ i ih =>
        simp only [walk,update,Complex.ofReal_one,one_mul,sub_self,zero_mul,add_zero,ih]
        ring
    rw [signal,signal,walk]
    simp only [update,hx,Complex.ofReal_one]
    ring
  refine ⟨left n,?_⟩
  induction n with
  | zero =>
    simp only [signal,walk,update,Complex.ofReal_one]
    ring
  | succ n ih =>
    have hn := left n
    have hn' := left (n+1)
    rw [pow_succ A (n+1)] at hn'
    rw [pow_succ (B*q) (n+1)]
    linear_combination hn' - A*hn + B*q*ih

private theorem vanish_shift {f g : ℕ → ℂ} {C : ℝ}
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 0))
    (hg : ∀ n, g n ≠ 0) (hC : 0 < C)
    (bound : ∀ n, ‖g (n+1)‖ ≤ C * ‖g n‖) :
    Tendsto (fun n => f (n+1) / g n) atTop (𝓝 0) := by
  have hh := h.comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hh (ε/C) (div_pos hε hC)] with n hn
  simp only [Function.comp_apply,dist_zero_right,norm_div] at hn
  rw [dist_zero_right,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (hg n))]
  have hh' := (div_lt_iff₀ (norm_pos_iff.mpr (hg (n+1)))).mp hn
  refine hh'.trans_le ?_
  calc
    _ ≤ ε/C * (C*‖g n‖) := mul_le_mul_of_nonneg_left (bound n) (div_pos hε hC).le
    _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hC.ne']

private theorem isolate {f g : ℕ → ℂ} {a b c d : ℂ}
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 0))
    (h' : Tendsto (fun n => f (n+1) / g n) atTop (𝓝 0))
    (he : ∀ n, 2 * (f (n+1) - a*f n) = b*c^(n+1))
    (hb : b ≠ 0) (hc : ‖c‖ = ‖d‖) :
    Tendsto (fun n => d^(n+1) / g n) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => c^(n+1) / g n) atTop (𝓝 0) := by
    have ht := (h'.sub (h.const_mul a)).const_mul (2/b)
    simp only [mul_zero,sub_zero] at ht
    refine ht.congr' (Eventually.of_forall (fun n => ?_))
    rw [← mul_div_assoc,← sub_div,← mul_div_assoc,div_mul_eq_mul_div,he n,
      mul_div_cancel_left₀ _ hb]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_div,norm_pow,hc,norm_zero] using hh.norm

variable {p q r s : ℝ} {z w : ℂ}

theorem edge_balance (hq : 0 ≤ q) (hQ : q ≤ 1) (hr : 0 < r) (hs : 0 < s)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : Tendsto (fun n => signal 1 q (r*z) (s*w) n / signal 1 q r s n) atTop (𝓝 0))
    (h₁ : (r:ℂ)*z+s*w-2*(s*w*q) ≠ 0) (h₂ : (s:ℂ)*w-r*z ≠ 0) :
    s*q=r ∧ q<1 := by
  let f := signal 1 q (r*z) (s*w)
  let g := signal 1 q r s
  have hg : ∀ n, g n ≠ 0 := signal_ne_zero zero_le_one le_rfl hq hQ hr hs
  have h' : Tendsto (fun n => f (n+1) / g n) atTop (𝓝 0) :=
    vanish_shift h hg (add_pos hr hs) (signal_growth_le zero_le_one le_rfl hq hQ hr hs)
  have u : Tendsto (fun n => (r:ℂ)^(n+1) / g n) atTop (𝓝 0) :=
    isolate h h' (fun n => (edge_residues q (r*z) (s*w) n).1) h₁ (by simp [hz])
  have v : Tendsto (fun n => ((s:ℂ)*q)^(n+1) / g n) atTop (𝓝 0) :=
    isolate h h' (fun n => (edge_residues q (r*z) (s*w) n).2) h₂ (by simp [hw])
  have hc : Tendsto (fun _ : ℕ => 2*((r:ℂ)-s*q)) atTop (𝓝 0) := by
    have hh := (u.const_mul ((r:ℂ)+s-2*(s*q))).sub (v.const_mul ((s:ℂ)-r))
    simp only [mul_zero,sub_zero] at hh
    refine hh.congr' (Eventually.of_forall (fun n => ?_))
    rw [← mul_div_assoc,← mul_div_assoc,← sub_div,div_eq_iff (hg n)]
    obtain ⟨h₁',h₂'⟩ := edge_residues q r s n
    unfold g
    linear_combination h₂' - h₁'
  have eq := tendsto_nhds_unique tendsto_const_nhds hc
  have e : s*q=r := by
    have he : (s:ℂ)*q=r := (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by norm_num))).symm
    exact_mod_cast he
  refine ⟨e,hQ.lt_of_ne ?_⟩
  rintro rfl
  rw [mul_one] at e
  subst s
  have hu : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 0) := by
    refine u.congr' (Eventually.of_forall (fun n => ?_))
    rw [show g n = (r:ℂ)^(n+1) from common_mode _ _ _ _,div_self]
    exact pow_ne_zero _ (by exact_mod_cast hr.ne')
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hu)

end Eighth
