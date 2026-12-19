import Frontier
namespace Xinghan.Spectrum
open Finset Xinghan.Uniform

/-- A real-valued comparison profile for the incidence histogram.
The two errors are one-sided, and the singletons can be undercounted. -/
noncomputable def defect (N j : ℕ) (T : Finset ℕ) (g : ℕ → ℝ) (q : ℕ) :=
  |(load N T q : ℝ) - g q| + 2 * max 0 (g q - (load N (solos N j) q : ℝ))

theorem incidence {N : ℕ} {T : Finset ℕ} (hk : ∀ p ∈ T, (label N p).card = 2) :
    ∑ q ∈ primePool N, (load N T q : ℝ) = 2*(T.card : ℝ) := by
  have h := load_sum N T (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [sum_congr (s₂:=T) (g:=fun _ => ((2:ℕ):ℚ)) rfl
    (fun p hp => by rw [hk p hp]),sum_const,nsmul_eq_mul,mul_comm] at h
  exact_mod_cast h.symm

theorem slope (m s g : ℝ) :
    g - (|m-g| + 2*max 0 (g-s)) ≤ m - 2*max 0 (m-s) := by
  rcases le_total m s with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    linarith only [le_abs_self (g-m),abs_sub_comm g m,le_max_left (0:ℝ) (g-s)]
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [le_abs_self (m-g),le_max_right (0:ℝ) (g-s)]

/-- The absolute deviation of the mixed histogram costs just one unit.
No uniform control over individual coefficients or prime labels. -/
theorem histogram {N j : ℕ} {T : Finset ℕ} (ht : pack N j T)
    (hk : ∀ p ∈ T, (label N p).card = 2) (g : ℕ → ℝ)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (∑ q ∈ primePool N, g q) - (∑ q ∈ primePool N, defect N j T g q) ≤
      6 * (energy N (activeRows N j) w : ℝ) := by
  have h := sum_le_sum (s:=primePool N) fun q _ =>
    slope (load N T q) (load N (solos N j) q) (g q)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,incidence hk] at h
  have a := aggregate N j T ht 1 (by norm_num) w hw
  unfold overload at a
  simp only [one_mul] at a
  have a' := (Rat.cast_le (K:=ℝ)).mpr a
  push_cast at a'
  exact h.trans (by linarith only [a'])

/-- Weighted square errors imply a uniform lower bound outside a finite
exceptional set. The scaling is invariant under subdivision of a bin. -/
noncomputable def risk (Q : Finset ℕ) (v e : ℕ → ℝ) :=
    ∑ q ∈ Q, (e q)^2 / v q

theorem risk_charge (Q : Finset ℕ) (v e : ℕ → ℝ)
    (hv : ∀ q ∈ Q, 0 ≤ v q) (he : ∀ q ∈ Q, v q = 0 → e q = 0) :
    (∑ q ∈ Q, e q) ≤ (∑ q ∈ Q, v q) / 4 + risk Q v e := by
  unfold risk
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rcases (hv q hq).eq_or_lt with h|h
  · rw [he q hq h.symm,← h]
    norm_num
  · rw [← sub_le_iff_le_add',le_div_iff₀ h]
    nlinarith only [sq_nonneg (e q - v q/2)]

end Xinghan.Spectrum
