import FibreKernel

namespace Xinghan.StepCost
open Finset Xinghan.FibreKernel
variable {α : Type*} [DecidableEq α]
noncomputable section

def prob (U : Finset α) (h : α → ℝ) (a : Finset α → ℝ) :=
  (∑ s ∈ U.powerset, mass h s * a s) / total U h

omit [DecidableEq α] in
theorem event_ratio (U : Finset α) (h : α → ℝ) (v : Finset α → ℝ) (t : ℝ) :
    prob U h (fun s => if v s ≤ t then 1 else 0) =
      (∑ s ∈ U.powerset with v s ≤ t, mass h s) / total U h := by
  simp [prob, sum_filter]

theorem bit (U : Finset α) (h : α → ℝ) (i : α) (hi : i ∈ U)
    (ht : 0 < total U h) (hh : 0 ≤ h i) :
    prob U h (hit {i}) = h i / (1 + h i) := by
  have hs : ({i} : Finset α) ⊆ U := singleton_subset_iff.mpr hi
  have e := mixed U h (empty_subset U) hs
  have hp (s : Finset α) : psi U h ∅ s = 1 := by simp [psi,tensor,neg,off]
  simp only [hp,one_mul,empty_subset,↓reduceIte,card_empty,pow_zero] at e
  unfold prob
  rw [e,div_eq_div_iff ht.ne' (by linarith)]
  unfold baseMass total
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun x => 1 + h x) hi]
  have he : (∏ j ∈ U.erase i, if j ∈ ({i} : Finset α) then h j else 1 + h j) =
      ∏ j ∈ U.erase i, (1 + h j) := by
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  rw [he]
  simp only [mem_singleton,↓reduceIte]
  ring

theorem drop_bit (U : Finset α) (h : α → ℝ) (i : α) (hi : i ∈ U)
    (ht : 0 < total U h) (hh : ∀ j, 0 ≤ h j) (a b : Finset α → ℝ)
    (hab : ∀ s ∈ U.powerset, 0 ≤ b s - a s ∧ b s - a s ≤ hit {i} s) :
    0 ≤ prob U h b - prob U h a ∧ prob U h b - prob U h a ≤ h i / (1+h i) := by
  rw [← bit U h i hi ht (hh i)]
  unfold prob
  rw [← sub_div, ← sum_sub_distrib]
  constructor
  · apply div_nonneg _ ht.le
    refine sum_nonneg fun s hs => ?_
    rw [← mul_sub]
    exact mul_nonneg (prod_nonneg fun j _ => hh j) (hab s hs).1
  apply div_le_div_of_nonneg_right _ ht.le
  refine sum_le_sum fun s hs => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hab s hs).2 (prod_nonneg fun j _ => hh j)

theorem crossing {a b r p : ℝ} (hl : a ≤ r) (hu : r ≤ b) (hs : b-a ≤ p) :
    |b-r| ≤ p := by rw [abs_of_nonneg (sub_nonneg.mpr hu)]; linarith

theorem erased_force {x y z : ℝ} (p : 0 < x) (bound : x*y ≤ z) :
    y ≤ z/x := (le_div_iff₀ p).mpr (by rwa [mul_comm])

end
end Xinghan.StepCost

