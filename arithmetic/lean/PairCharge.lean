import Mathlib
namespace Xinghan.PairCharge
open Finset
noncomputable section
set_option maxHeartbeats 900000

theorem charge (I : Finset ℕ) (p a : ℕ → ℝ) (D M : ℝ) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (c : ∑ j ∈ I, p j ^ 2 ≤ D^2) (z : ∑ j ∈ I, a j ^ 2 ≤ M^2) :
    |∑ j ∈ I, p j * a j| ≤ D * M := by
  apply le_of_sq_le_sq _ (mul_nonneg hd hm)
  rw [sq_abs,mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq I p a).trans
    (mul_le_mul c z (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem singleton (I : Finset ℕ) (p a : ℕ → ℝ) (i : ℕ) (D M : ℝ)
    (hd : 0 ≤ D) (hm : 0 ≤ M)
    (c : ∑ j ∈ I, p j ^ 2 ≤ D^2) (z : ∑ j ∈ I, a j ^ 2 ≤ M^2)
    (obs : |a i + ∑ j ∈ I, p j * a j| ≤ 1) : |a i| ≤ 1 + D*M := by
  have m := charge I p a D M hd hm c z
  have e := abs_sub (a i + ∑ j ∈ I, p j * a j) (∑ j ∈ I, p j * a j)
  rw [add_sub_cancel_right] at e
  exact e.trans (add_le_add obs m)

theorem pair (I U : Finset ℕ) (p a : ℕ → ℝ) (D M : ℝ)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (sub : U ⊆ I) (num : U.card ≤ 2)
    (fac : ∀ j ∈ U, |p j| ≤ D ∧ |a j| ≤ 1+D*M)
    (c : ∑ j ∈ I \ U, p j ^ 2 ≤ (D^2)^2) (z : ∑ j ∈ I, a j ^ 2 ≤ M^2) :
    |∑ j ∈ I, p j * a j| ≤ (2 + 3*D*M)*D := by
  have zu : ∑ j ∈ I \ U, a j ^ 2 ≤ M^2 := le_trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)) z
  have m := charge (I \ U) p a (D^2) M (sq_nonneg D) hm c zu
  have k : |∑ j ∈ U, p j * a j| ≤ 2*(D*(1+D*M)) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _j ∈ U, D*(1+D*M) := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        exact mul_le_mul (fac i hi).1 (fac i hi).2 (abs_nonneg _) hd
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)
  rw [← sum_sdiff sub]
  refine le_trans (abs_add_le _ _) ?_
  linarith

end
end Xinghan.PairCharge
