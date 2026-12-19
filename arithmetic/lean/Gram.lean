import Mathlib

open Finset ComplexConjugate
namespace Xinghan.Spectrum
variable {ι κ : Type*}

theorem energy_identity (S : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ S, ‖f i‖ ^ 2) = ‖∑ i ∈ S, f i * conj (f i)‖ := by
  simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

theorem dual_sum (S : Finset ι) (T : Finset κ) (A : ι → κ → ℂ) (b : κ → ℂ)
    (h : ι → ℂ) (hh : ∀ i, h i = ∑ t ∈ T, A i t * b t) (R : ℝ) :
    2 * R * (∑ i ∈ S, ‖h i‖^2) ≤ R^2 * (∑ t ∈ T, ‖b t‖^2) +
      ∑ t ∈ T, ‖∑ i ∈ S, conj (h i) * A i t‖^2 := by
  let v := fun t => ∑ i ∈ S, conj (h i) * A i t
  have e : (∑ i ∈ S, h i * conj (h i)) = ∑ t ∈ T, v t * b t := by
    simp only [v,sum_mul]
    rw [sum_comm (s:=T)]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc,← mul_sum,← hh]
    exact mul_comm _ _
  have u : (∑ i ∈ S, ‖h i‖^2) ≤ ∑ t ∈ T, ‖v t‖*‖b t‖ := by
    rw [energy_identity,e]
    simpa only [norm_mul] using norm_sum_le T (fun t => v t*b t)
  rcases le_total R 0 with hr|hr
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (sum_nonneg fun i _ => sq_nonneg _)) (by positivity)
  apply (mul_le_mul_of_nonneg_left u (show 0 ≤ 2*R by positivity)).trans
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  change _ ≤ _ + ‖v t‖^2
  nlinarith only [sq_nonneg (R*‖b t‖-‖v t‖)]

noncomputable def gram (T : Finset κ) (A : ι → κ → ℂ) (i k : ι) :=
  ∑ t ∈ T, A i t * conj (A k t)

theorem expand_gram (S : Finset ι) (T : Finset κ) (A : ι → κ → ℂ) (h : ι → ℂ) :
    (∑ t ∈ T, ‖∑ i ∈ S, conj (h i) * A i t‖^2) =
      ‖∑ i ∈ S, ∑ k ∈ S, (conj (h i)*h k) * gram T A i k‖ := by
  rw [energy_identity]
  congr 1
  rw [sum_comm (s:=S) (t:=S)]
  simp only [map_sum,map_mul,starRingEnd_self_apply,gram,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  apply sum_congr rfl
  intro t _
  ring

theorem gram_bound (S : Finset ι) (T : Finset κ) (A : ι → κ → ℂ)
    (h : ι → ℂ) (R : ℝ)
    (hr : ∀ i ∈ S, ∑ k ∈ S, ‖gram T A i k‖ ≤ R) :
    (∑ t ∈ T, ‖∑ i ∈ S, conj (h i) * A i t‖^2) ≤
      R * ∑ i ∈ S, ‖h i‖^2 := by
  have sym (i k : ι) : ‖gram T A i k‖ = ‖gram T A k i‖ := by
    have e : gram T A i k = conj (gram T A k i) := by
      simp only [gram,map_sum,map_mul,starRingEnd_self_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [e,Complex.norm_conj]
  let F := fun i k => ‖h i‖^2 * ‖gram T A i k‖
  have hf : (∑ i ∈ S, ∑ k ∈ S, F i k) ≤ R * ∑ i ∈ S, ‖h i‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    unfold F
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  rw [expand_gram]
  apply (norm_sum_le _ _).trans
  have hbound : (∑ i ∈ S, ∑ k ∈ S, (F i k + F k i)/2) ≤
      R * ∑ i ∈ S, ‖h i‖^2 := by
    simp only [← sum_div,sum_add_distrib]
    rw [sum_comm (f:=fun i k => F k i)]
    linarith only [hf]
  apply le_trans _ hbound
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  unfold F
  rw [norm_mul,norm_mul,Complex.norm_conj,sym k i]
  nlinarith only [mul_nonneg (sq_nonneg (‖h i‖-‖h k‖)) (norm_nonneg (gram T A i k))]

theorem schur (S : Finset ι) (T : Finset κ) (A : ι → κ → ℂ) (b : κ → ℂ)
    (R : ℝ) (hp : 0 < R) (hr : ∀ i ∈ S, ∑ k ∈ S, ‖gram T A i k‖ ≤ R) :
    (∑ i ∈ S, ‖∑ t ∈ T, A i t * b t‖^2) ≤ R * ∑ t ∈ T, ‖b t‖^2 := by
  let h := fun i => ∑ t ∈ T, A i t * b t
  apply le_of_mul_le_mul_left _ hp
  linarith only [dual_sum S T A b h (fun _ => rfl) R,gram_bound S T A h R hr]

end Xinghan.Spectrum
