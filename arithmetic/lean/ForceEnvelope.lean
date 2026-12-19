import ForceDual

namespace Xinghan.Force
open Finset
open scoped Classical

variable {ι : Type*}

/-- The signed estimate is below the product of the indicators. -/
theorem lower_product (s : Finset ι) (Z U D : ι → ℝ)
    (hz : ∀ i, 0 ≤ Z i) (hu : ∀ i, Z i ≤ U i)
    (hd : ∀ i, U i ≤ Z i + D i) :
    (∏ i ∈ s, U i) - (∏ i ∈ s, Z i) ≤
      ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j := by
  have hU (i : ι) : 0 ≤ U i := (hz i).trans (hu i)
  have hD (i : ι) : 0 ≤ D i := by linarith only [hu i,hd i]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha]
    have hi : (∑ i ∈ s, D i * ∏ j ∈ (insert a s).erase i, U j) =
        U a * ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hn : i ≠ a := by rintro rfl; exact ha hi
      have hna : a ∉ s.erase i := fun h => ha (mem_erase.mp h).2
      have he : (insert a s).erase i = insert a (s.erase i) := by
        ext x
        by_cases h : x = a
        · simp [h,hn.symm]
        · simp [h]
      rw [he,prod_insert hna,mul_left_comm]
    rw [hi]
    have hp : (∏ i ∈ s, Z i) ≤ ∏ i ∈ s, U i :=
      prod_le_prod₀ (fun i _ => hz i) (fun i _ => hu i)
    have h1 := mul_le_mul_of_nonneg_left ih (hU a)
    have h2 := mul_le_mul_of_nonneg_right (hd a)
      (prod_nonneg (s:=s) (fun i _ => hz i))
    have h3 := mul_le_mul_of_nonneg_left hp (hD a)
    linarith only [h1,h2,h3]

/-- The same correction with its sign reversed dominates the absolute value. -/
theorem envelope (s : Finset ι) (U D : ι → ℝ)
    (hu : ∀ i, 0 ≤ U i) (hd : ∀ i, 0 ≤ D i) :
    |(∏ i ∈ s, U i) - ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j| ≤
      (∏ i ∈ s, U i) + ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j := by
  have hp : 0 ≤ ∏ i ∈ s, U i := prod_nonneg (fun i _ => hu i)
  have ht : 0 ≤ ∑ i ∈ s, D i * ∏ j ∈ s.erase i, U j :=
    sum_nonneg (fun i _ => mul_nonneg (hd i) (prod_nonneg (fun j _ => hu j)))
  exact abs_sub_le_iff.mpr ⟨by linarith only [ht],by linarith only [hp]⟩

/-- Applying a minorant to a nonnegative function does not require the
minorant itself to be positive. -/
theorem signed_below {R P : Finset ι} (hr : R ⊆ P) (V F : ι → ℝ)
    (hv : ∀ i ∈ P, V i ≤ if i ∈ R then (1:ℝ) else 0) :
    ∑ i ∈ P, V i * (F i)^2 ≤ ∑ i ∈ R, (F i)^2 := by
  calc
    _ ≤ ∑ i ∈ P, if i ∈ R then (F i)^2 else 0 := by
      refine sum_le_sum fun i hi => ?_
      simpa [ite_mul] using mul_le_mul_of_nonneg_right (hv i hi) (sq_nonneg (F i))
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hr]

end Xinghan.Force
