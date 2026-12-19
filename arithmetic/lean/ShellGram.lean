import MixedGram

namespace Xinghan.Shell
open Finset

variable {ι : Type*} {D H : Finset ι} {A B : ι → ι → ℝ} {g v : ι → ℝ}
    {e₀ e₁ k₀ k₁ q total empty active cross mixed M : ℝ}

/-- Distinct inverse bounds can be used on different blocks. No bound on v. -/
theorem two_blocks (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (h₀ : ∀ i ∈ D, ∑ j ∈ D, |A i j| ≤ e₀ * g i)
    (h₁ : ∀ i ∈ H, ∑ j ∈ H, |B i j| ≤ e₁ * g i)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hv₀ : ∑ i ∈ D, g i * (v i)^2 ≤ k₀ * q)
    (hv₁ : ∑ i ∈ H, g i * (v i)^2 ≤ k₁ * q)
    (ht : total - q = (∑ i ∈ D, ∑ j ∈ D, A i j * v i * v j) +
         ∑ i ∈ H, ∑ j ∈ H, B i j * v i * v j) :
    |total - q| ≤ (e₀ * k₀ + e₁ * k₁) * q := by
  rw [ht,add_mul]
  exact le_trans (abs_add_le _ _) (add_le_add
    (Mixed.gram_error v ha h₀ he₀ hv₀) (Mixed.gram_error v hb h₁ he₁ hv₁))

/-- Only the active part contributes to the difference of the two statistics. -/
theorem same_empty (hq : 0 ≤ q) (ht : |total - q| ≤ q / 2)
    (hc : |cross| ≤ q / 4) (hf : total = empty + active)
    (hu : cross = empty + mixed) (hcs : mixed^2 ≤ M * active) :
    q/8 ≤ active ∨ (q/8)^2 ≤ M * active := by
  by_cases h : q/8 ≤ active
  · exact Or.inl h
  right
  have hs : q/8 ≤ -mixed := by linarith [(abs_le.mp ht).1, (abs_le.mp hc).2]
  have := pow_le_pow_left₀ (by positivity : 0 ≤ q/8) hs 2
  rw [neg_sq] at this
  exact this.trans hcs

/-- Finite form of the active-energy alternative. -/
theorem active_bound (hq : 0 ≤ q)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (h₀ : ∀ i ∈ D, ∑ j ∈ D, |A i j| ≤ e₀ * g i)
    (h₁ : ∀ i ∈ H, ∑ j ∈ H, |B i j| ≤ e₁ * g i)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (hv₀ : ∑ i ∈ D, g i * (v i)^2 ≤ k₀ * q)
    (hv₁ : ∑ i ∈ H, g i * (v i)^2 ≤ k₁ * q)
    (ht : total - q = (∑ i ∈ D, ∑ j ∈ D, A i j * v i * v j) +
         ∑ i ∈ H, ∑ j ∈ H, B i j * v i * v j)
    (herr : e₀ * k₀ + e₁ * k₁ ≤ 1/2)
    (hc : |cross| ≤ q / 4) (hf : total = empty + active)
    (hu : cross = empty + mixed) (hcs : mixed^2 ≤ M * active) :
    q/8 ≤ active ∨ (q/8)^2 ≤ M * active := by
  apply same_empty hq _ hc hf hu hcs
  exact (two_blocks ha hb h₀ h₁ he₀ he₁ hv₀ hv₁ ht).trans
    (by linarith [mul_le_mul_of_nonneg_right herr hq])

/-- Incidence transfer. R can be restricted to just the columns above the cut. -/
theorem restricted_inverse [DecidableEq ι] {R : Finset ι} {S : ι → Finset ι} {z : ι → ℝ}
    {J C : ℝ} (hJ : 0 ≤ J) (hz : ∀ r ∈ R, 0 ≤ z r)
    (hsub : ∀ d ∈ H, S d ⊆ R)
    (hcs : ∀ d ∈ H, g d * (v d)^2 ≤ J * ∑ r ∈ S d, z r)
    (hcnt : ∀ r ∈ R, ((H.filter (fun d => r ∈ S d)).card : ℝ) ≤ C)
    (hC : 0 ≤ C) (hq : ∑ r ∈ R, z r ≤ q) :
    ∑ d ∈ H, g d * (v d)^2 ≤ (J*C) * q := by
  classical
  calc
    _ ≤ ∑ d ∈ H, J * ∑ r ∈ S d, z r := sum_le_sum hcs
    _ = J * ∑ r ∈ R, ((H.filter (fun d => r ∈ S d)).card : ℝ) * z r := by
      rw [← mul_sum]
      congr 1
      calc
        _ = ∑ d ∈ H, ∑ r ∈ R, if r ∈ S d then z r else 0 := by
          refine sum_congr rfl fun d hd => ?_
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hsub d hd)]
        _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ J * ∑ r ∈ R, C * z r :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_right (hcnt r hr) (hz r hr)) hJ
    _ ≤ _ := by
      rw [← mul_sum,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hq (mul_nonneg hJ hC)

end Xinghan.Shell
