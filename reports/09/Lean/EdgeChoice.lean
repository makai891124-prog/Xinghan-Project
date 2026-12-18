import EdgeExpect

/-! Serial dependence can switch the cheaper endpoint device at every horizon.
The comparison includes both deterministic endpoints and the fair tie. -/
open Seventh.Turn Sixth.Response
noncomputable section
namespace Eighth.Choice

variable {M a p : ℝ}

private theorem anti_cone (ha : 0 < a) (hM : a < M) (hp : 0 ≤ p) (hρ : 2*p ≤ 1)
    (n : ℕ) : 0 ≤ gap (M+a) (M-a) p n ∧
    M*gap (M+a) (M-a) p n ≤ a*total (M+a) (M-a) p n := by
  induction n with
  | zero => rw [gap_zero,total_zero,mul_comm];exact ⟨ha.le,le_rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have hg := mul_nonneg (mul_nonneg (ha.trans hM).le hp) h₁
    have hd := mul_nonneg (mul_nonneg (sub_nonneg.mpr
      (show a^2 ≤ M^2 by nlinarith)) (sub_nonneg.mpr hρ)) h₁
    rw [gap_step,total_step]
    constructor
    · linear_combination h₂ + 2*hg
    · linear_combination hd

theorem anti_pays_less (ha : 0 < a) (hM : a < M) (hp : 0 ≤ p) (hρ : 2*p < 1)
    (n : ℕ) : total (M+a) (M-a) p (n+1) < M^(n+2) := by
  induction n with
  | zero =>
    rw [total_step,total_zero,gap_zero]
    have h := mul_pos (mul_pos ha (sub_pos.mpr hρ)) ha
    norm_num
    linarith
  | succ n ih =>
    rw [total_step _ _ _ (n+1),show n+1+2 = n+2+1 by omega,pow_succ' M (n+2)]
    have h := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hρ.le))
      (anti_cone ha hM hp hρ.le (n+1)).1
    exact lt_of_le_of_lt (add_le_of_nonpos_right h) (mul_lt_mul_of_pos_left ih (ha.trans hM))

private theorem persist_pos (ha : 0 < a) (hM : a < M) (hρ : 1 ≤ 2*p) (n : ℕ) :
    0 < total (M+a) (M-a) p n ∧ 0 < gap (M+a) (M-a) p n := by
  induction n with
  | zero => rw [total_zero,gap_zero];exact ⟨ha.trans hM,ha⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have h := sub_nonneg.mpr hρ
    have h₃ := ha.trans hM
    rw [total_step,gap_step]
    constructor <;> positivity

theorem persist_pays_more (ha : 0 < a) (hM : a < M) (hρ : 1 < 2*p) (n : ℕ) :
    M^(n+2) < total (M+a) (M-a) p (n+1) := by
  induction n with
  | zero =>
    rw [total_step,total_zero,gap_zero]
    have h := mul_pos (mul_pos ha (sub_pos.mpr hρ)) ha
    norm_num
    linarith
  | succ n ih =>
    rw [total_step _ _ _ (n+1),show n+1+2 = n+2+1 by omega,pow_succ' M (n+2)]
    have h := mul_pos (mul_pos ha (sub_pos.mpr hρ)) (persist_pos ha hM hρ.le (n+1)).2
    exact (mul_lt_mul_of_pos_left ih (ha.trans hM)).trans (lt_add_of_pos_right _ h)

theorem fair_tie (M a : ℝ) (hρ : 2*p = 1) (n : ℕ) :
    total (M+a) (M-a) p n = M^(n+1) := by
  induction n with
  | zero => rw [total_zero,pow_one]
  | succ n ih => rw [total_step,ih,hρ,sub_self,mul_zero,zero_mul,add_zero,pow_succ' M (n+1)]

theorem square_cost {J : Op} (hJ : J^2 = -1) (m : ℤ) (p : ℝ) (n : ℕ) :
    expected J m p n = ((m:ℝ)^2+1)^(n+1) := by
  have h := forced_count hJ m
  rw [expected_eq,h.1,h.2,baseline]
  push_cast
  have e : (m.natAbs:ℝ) = |(m:ℝ)| := calc
    _ = (((m.natAbs:ℤ)):ℝ) := by simp
    _ = |(m:ℝ)| := by rw [Int.natCast_natAbs,Int.cast_abs]
  rw [e,sq_abs]

theorem hex_cost (m : ℤ) (p : ℝ) (n : ℕ) :
    expected hex m p n = total ((m:ℝ)^2+1+m) ((m:ℝ)^2+1-m) p n := by
  have h₁ : (count (plus hex m) : ℤ) = m^2+1+m := by
    rw [count_exact,det_plus,show tr hex = 1 by decide,show det hex = 1 by decide]
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (2*m+1)])]
    ring
  have h₂ : (count (minus hex m) : ℤ) = m^2+1-m := by
    rw [count_exact,det_minus,show tr hex = 1 by decide,show det hex = 1 by decide]
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (2*m-1)])]
    ring
  rw [expected_eq,show (count (plus hex m) : ℝ) = (m:ℝ)^2+1+m by exact_mod_cast h₁,
    show (count (minus hex m) : ℝ) = (m:ℝ)^2+1-m by exact_mod_cast h₂]

/-- n+1 transitions, hence an arbitrary horizon of at least two operations. -/
theorem endpoint_choice {J : Op} (hJ : J^2 = -1) {m : ℤ} (hm : 0 < m)
    (hp : 0 ≤ p) (_hP : p ≤ 1) (n : ℕ) :
    (expected hex m p (n+1) < expected J m p (n+1) ↔ 2*p < 1) ∧
    (expected hex m p (n+1) = expected J m p (n+1) ↔ 2*p = 1) ∧
    (expected J m p (n+1) < expected hex m p (n+1) ↔ 1 < 2*p) := by
  rw [square_cost hJ,hex_cost]
  have ha : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM : (m:ℝ) < (m:ℝ)^2+1 := by nlinarith [sq_nonneg (2*(m:ℝ)-1)]
  rcases lt_trichotomy (2*p) 1 with h|h|h
  · have h₁ := anti_pays_less ha hM hp h n
    simp [h,h₁,h.ne,h₁.ne,not_lt.mpr h.le,not_lt.mpr h₁.le]
  · rw [fair_tie _ _ h]
    simp [h]
  · have h₁ := persist_pays_more ha hM h n
    simp [h,h₁,h.ne',h₁.ne',not_lt.mpr h.le,not_lt.mpr h₁.le]

end Eighth.Choice
