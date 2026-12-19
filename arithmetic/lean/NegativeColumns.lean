import Mathlib
namespace Xinghan.NegativeColumns
open Finset

noncomputable def pay (a : ℝ) := min 1 (max 0 (-a))

theorem range_pay (a : ℝ) : 0 ≤ pay a ∧ pay a ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clipped {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    1 - 2 * ∑ i ∈ s, pay (w i) ≤ (1 + ∑ i ∈ s, w i)^2 := by
  by_cases h : ∀ i ∈ s, -w i ≤ 1
  · have ha : ∑ i ∈ s, -w i ≤ ∑ i ∈ s, pay (w i) :=
      sum_le_sum (fun i hi => le_min (h i hi) (le_max_right _ _))
    rw [sum_neg_distrib] at ha
    nlinarith [sq_nonneg (∑ i ∈ s, w i)]
  · push Not at h
    obtain ⟨i,hi,hh⟩ := h
    have h1 := single_le_sum (f := fun j => pay (w j)) (fun j _ => (range_pay _).1) hi
    have h2 : 1 ≤ pay (w i) := le_min le_rfl (hh.le.trans (le_max_right _ _))
    linarith [sq_nonneg (1 + ∑ i ∈ s, w i)]

theorem forced {ι X : Type*} (s : Finset X) (t : Finset ι)
    (w : ι → ℝ) (hit : X → ι → Prop) [∀ x i, Decidable (hit x i)]
    (A B : ℝ) (hB : 0 ≤ B)
    (price : ι → ℝ) (small : ∑ i ∈ t, pay (w i) * price i ≤ A)
    (upper : ∀ i ∈ t, ((s.filter (fun x => hit x i)).card : ℝ) ≤ B * price i) :
    (s.card : ℝ) - 2*(B*A) ≤
      ∑ x ∈ s, (1 + ∑ i ∈ t.filter (hit x), w i)^2 := by
  have k : ∑ x ∈ s, ∑ i ∈ t.filter (hit x), pay (w i) ≤ B*A := by
    calc
      _ = ∑ i ∈ t, ((s.filter (fun x => hit x i)).card : ℝ) * pay (w i) := by
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ t, B*(pay (w i)*price i) := by
        apply sum_le_sum
        intro i hi
        rw [mul_comm (pay (w i)) _,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (upper i hi) (range_pay _).1
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left small hB
  have z := sum_le_sum (s:=s) (fun x _ => clipped (t.filter (hit x)) w)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at z
  linarith

theorem count {ι : Type*} (s : Finset ι) (a : ι → ℝ) (A D : ℝ)
    (hD : 0 < D) (ha : ∀ i ∈ s, a i ≤ D⁻¹) (lo : A ≤ ∑ i ∈ s, a i) :
    D*A ≤ (s.card : ℝ) := by
  have h := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
  rw [mul_comm]
  exact (le_div_iff₀ hD).mp (lo.trans h)
end Xinghan.NegativeColumns
