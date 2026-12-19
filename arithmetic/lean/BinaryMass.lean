import BoundaryGram
namespace Xinghan.BinaryMass
open Finset
variable {ι : Type*}

/-- Schur's weighted comparison with a separate norm on the boundary.
The choice W = 2^(number of very small factors) is made in the paper. -/
theorem edge (R : Finset ι) (M : ι → ι → ℝ) (v W g : ι → ℝ)
    (K Q : ℝ) (hk : 0 ≤ K) (hp : ∀ i ∈ R, 0 < W i)
    (hs : ∀ i j, M i j = M j i)
    (hr : ∀ i ∈ R, ∑ j ∈ R, |M i j| * (W j)^2 ≤ K * g i * W i)
    (hn : ∑ i ∈ R, g i * (v i)^2 / W i ≤ Q) :
    |BoundaryGram.form R M v| ≤ K*Q := by
  let V (i j : ι) := |M i j| * (W j)^2 * (v i)^2 / (W i)^2
  have row : (∑ i ∈ R, ∑ j ∈ R, V i j) ≤ K*Q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn hk)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hw := hp i hi
    simp only [V,← sum_div,← sum_mul]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)) (sq_nonneg _)) ?_
    apply le_of_eq
    field_simp
  have row' : (∑ i ∈ R, ∑ j ∈ R, V j i) ≤ K*Q := by rw [sum_comm];exact row
  unfold BoundaryGram.form
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ R, ∑ j ∈ R, (V i j + V j i)/2 := by
      refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
      refine sum_le_sum fun j hj => ?_
      have hw := hp i hi
      have hz := hp j hj
      have a := mul_nonneg (abs_nonneg (M i j))
        (sq_nonneg (|v i| * (W j)^2 - |v j| * (W i)^2))
      simp only [V,abs_mul,hs j i]
      field_simp
      simp only [sub_sq,sq_abs,mul_pow] at a
      linarith only [a]
    _ ≤ K*Q := by simp only [← sum_div,sum_add_distrib];linarith only [row,row']

/-- If even the most massive k words leave c mass outside,
at least k+1 different words each have mass at least c / total. -/
theorem many [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (c : ℝ) (hc : 0 < c) (k : ℕ)
    (h : ∀ S : Finset ι, S.card ≤ k → c ≤ ∑ i ∈ univ \ S, f i) :
    k < (univ.filter fun i => c ≤ Fintype.card ι * f i).card := by
  classical
  let S := univ.filter fun i => c ≤ Fintype.card ι * f i
  by_contra! hn
  have hl := h S hn
  have he : (univ \ S).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at hl
    exact hc.not_ge hl
  have hh : ∑ i ∈ univ \ S, (Fintype.card ι:ℝ) * f i < ∑ _i ∈ univ \ S, c := by
    refine sum_lt_sum_of_nonempty he fun i hi => ?_
    have := (mem_sdiff.mp hi).2
    simpa [S] using this
  rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
  have ha : ((univ \ S).card:ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
  exact hh.not_ge ((mul_le_mul_of_nonneg_right ha hc.le).trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)))

end Xinghan.BinaryMass
