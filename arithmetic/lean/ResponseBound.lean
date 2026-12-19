import Mathlib
import ResidualPath

namespace Xinghan.ResponseBound
open Finset Xinghan.ResidualPath

variable {X I : Finset ℕ} {v : ℕ → ℕ → ℝ} {f : ℕ → ℝ}

theorem check_normal (b : ℝ) (_hb : 0 < b) (y a : ℕ → ℝ)
    (hy : ∀ x ∈ X, y x = b + ∑ i ∈ I, a i * v i x)
    (eqs : ∀ i ∈ I, ∑ x ∈ X, y x * v i x = 0) :
    ∀ w : ℕ → ℝ, ∑ x ∈ X, y x ^ 2 ≤ b ^ 2 * en X (res v I w) := by
  intro w
  let u := fun i => b * w i + a i
  have hzero : ∑ x ∈ X, y x * (∑ i ∈ I, u i * v i x) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    simp_rw [mul_left_comm (y _) (u i)]
    rw [← mul_sum,eqs i hi,mul_zero]
  have hsum : (∑ x ∈ X, y x ^ 2) -
        2 * ∑ x ∈ X, y x * (∑ i ∈ I, u i * v i x) ≤ b ^ 2 * en X (res v I w) := by
    unfold en
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    have hm : (∑ i ∈ I, u i * v i x) = y x - b * res v I w x := by
      rw [hy x hx]
      simp only [u,res,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
      ring
    rw [hm]
    nlinarith [sq_nonneg (y x - b * res v I w x)]
  simpa only [hzero,mul_zero,sub_zero] using hsum

theorem private_rows {C : Finset ℕ} (pick : ℕ → ℕ)
    (hv : ∀ i ∈ C, pick i ∈ X) (h1 : ∀ i ∈ C, v i (pick i) = 1)
    (h0 : ∀ i ∈ C, ∀ j ∈ C, j ≠ i → v j (pick i) = 0)
    (w : ℕ → ℝ) (hz : ∀ x ∈ X, ∑ i ∈ C, w i * v i x = 0) :
    ∀ i ∈ C, w i = 0 := by
  intro i hi
  have he := hz _ (hv _ hi)
  rw [sum_eq_single_of_mem i hi (fun j hj ne => by rw [h0 i hi j hj ne,mul_zero]),
      h1 i hi,mul_one] at he
  exact he

theorem deleting (X Z : Finset ℕ) (hz : Z ⊆ X) (a b : ℕ → ℝ)
    (h : ∀ x ∈ X, x ∉ Z → a x = b x) :
    en X a ≤ en X b + en Z a := by
  unfold en
  rw [← sum_sdiff hz (f := fun x => (a x)^2)]
  gcongr
  calc
    _ = ∑ x ∈ X \ Z, b x ^ 2 := sum_congr rfl fun x hx => by
      rw [h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)

theorem erase_cover (Z C : Finset ℕ) (u : ℕ → ℝ) (H : ℕ → Finset ℕ)
    (hsub : ∀ x ∈ Z, H x ⊆ C) (k : ℝ) (hk : 0 ≤ k)
    (hkx : ∀ x ∈ Z, ((H x).card : ℝ) ≤ k)
    (loss : ℕ → ℝ) (hl : ∀ i ∈ C, ((Z.filter fun x => i ∈ H x).card : ℝ) ≤ loss i) :
    (∑ x ∈ Z, (∑ i ∈ H x, u i)^2) ≤ k * ∑ i ∈ C, loss i * (u i)^2 := by
  calc
    _ ≤ ∑ x ∈ Z, k * ∑ i ∈ C, if i ∈ H x then (u i)^2 else 0 := by
      refine sum_le_sum fun x hx => ?_
      have a := sum_mul_sq_le_sq_mul_sq (H x) (fun _ => (1:ℝ)) u
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
      have he : C.filter (· ∈ H x) = H x := by
        ext i
        simp only [mem_filter]
        exact and_iff_right_of_imp (fun hi => hsub x hx hi)
      rw [← sum_filter,he]
      exact a.trans (mul_le_mul_of_nonneg_right (hkx x hx) (sum_nonneg (fun _ _ => sq_nonneg _)))
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ hk
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hl i hi) (sq_nonneg _)

end Xinghan.ResponseBound
