import Mathlib
namespace Xinghan.Endpoint
open Finset
open scoped Classical

variable {α β : Type*}

noncomputable def cap (T x : ℝ) := min T (max (-T) x)

def mixed (D : Finset β) (w : β → ℝ) (M : ℝ) : Prop :=
  (∃ i ∈ D, M < w i) ∧ (∃ j ∈ D, w j < -M)

private theorem negCap {T : ℝ} (ht : 0 ≤ T) (x : ℝ) :
    cap T (-x) = - cap T x := by
  unfold cap
  rcases le_total T x with h|h
  · rw [max_eq_left (by linarith),min_eq_right (by linarith),
        max_eq_right (by linarith),min_eq_left h]
  rcases le_total (-T) x with u|u
  · rw [max_eq_right (by linarith),min_eq_right (by linarith),
        max_eq_right u,min_eq_right h]
  · rw [max_eq_right (by linarith),min_eq_left (by linarith),
        max_eq_left u,min_eq_right (by linarith),neg_neg]

private theorem oneSide (D : Finset β) (w : β → ℝ) {M T : ℝ}
    (hm : 0 ≤ M) (ht : M ≤ T) (hc : D.card * M ≤ T)
    (hl : ∀ i ∈ D, -M ≤ w i) :
    |∑ i ∈ D, cap T (w i)| ≤ |∑ i ∈ D, w i| := by
  have eq : ∀ i ∈ D, cap T (w i) = min T (w i) := by
    intro i hi
    rw [cap,max_eq_right (by linarith only [hl i hi,ht])]
  by_cases h : ∀ i ∈ D, w i ≤ T
  · exact le_of_eq (congrArg (fun x : ℝ => |x|) (sum_congr rfl fun i hi =>
      (eq i hi).trans (min_eq_right (h i hi))))
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  have a := single_le_sum (f := fun j => cap T (w j) + M) (s := D)
    (fun j hj => by
      rw [eq j hj]
      have hj' : -M ≤ min T (w j) := le_min (by linarith) (hl j hj)
      linarith only [hj']) hi
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,eq i hi,min_eq_left h.le] at a
  have b : 0 ≤ ∑ j ∈ D, cap T (w j) := by linarith only [a,hc,hm]
  rw [abs_of_nonneg b]
  exact le_trans (sum_le_sum fun j hj => (eq j hj).trans_le (min_le_right _ _))
    (le_abs_self _)

/-- If both signs of exceptional weights are not seen on this row, truncation
does not increase the absolute value of the entire response. -/
theorem truncate (D : Finset β) (w : β → ℝ) {M T : ℝ}
    (hm : 0 ≤ M) (ht : M ≤ T) (hc : D.card * M ≤ T)
    (h : ¬mixed D w M) :
    |∑ i ∈ D, cap T (w i)| ≤ |∑ i ∈ D, w i| := by
  by_cases z : ∃ i ∈ D, M < w i
  · refine oneSide D w hm ht hc fun i hi => ?_
    exact le_of_not_gt fun u => h ⟨z,i,hi,u⟩
  have b := oneSide D (fun i => -w i) hm ht hc (fun i hi =>
    neg_le_neg (le_of_not_gt fun u => z ⟨i,hi,u⟩))
  simpa only [negCap (hm.trans ht),sum_neg_distrib,abs_neg] using b

/-- Energy after truncation on active rough rows. Take B = 2^k and T = BM + 2.
The row sets include the constant column. -/
theorem truncated_energy (R : Finset α) (D : α → Finset β) (w : β → ℝ)
    {M T B : ℝ} (hm : 0 ≤ M) (ht : M ≤ T) (hc : B*M ≤ T)
    (hd : ∀ p ∈ R, ((D p).card : ℝ) ≤ B) :
    (∑ p ∈ R, (∑ i ∈ D p, cap T (w i))^2) ≤
      (∑ p ∈ R, (∑ i ∈ D p, w i)^2) +
      (B*T)^2 * (R.filter (fun p => mixed (D p) w M)).card := by
  rw [mul_comm ((B*T)^2),← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · have a : |∑ i ∈ D p, cap T (w i)| ≤ B*T := by
      calc
        _ ≤ ∑ i ∈ D p, |cap T (w i)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ D p, T := by
          refine sum_le_sum fun i _ => abs_le.mpr ⟨?_,min_le_left _ _⟩
          exact le_min (by linarith) (le_max_left _ _)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hd p hp) (hm.trans ht)
    exact le_trans (sq_le_sq.mpr (a.trans (le_abs_self _)))
      (le_add_of_nonneg_left (sq_nonneg _))
  · rename_i hn
    rw [add_zero]
    exact sq_le_sq.mpr (truncate _ w hm ht
      ((mul_le_mul_of_nonneg_right (hd p hp) hm).trans hc) hn)

end Xinghan.Endpoint
