import MixedGram

namespace Xinghan.Force
open Finset
open scoped Classical

variable {α β : Type*} {P R A : Finset α} {D : Finset β} {F T : α → ℝ}

/-- Weighted column test, requiring no pair of unknown columns to be multiplied. -/
theorem weighted_column (P : Finset α) (D : Finset β) (v : β → ℝ) (T : α → ℝ)
    (X : β → α → ℝ) (s : β → ℝ) (hs : ∀ i ∈ D, 0 < s i) :
    (∑ p ∈ P, T p * (∑ i ∈ D, v i * X i p))^2 ≤
      (∑ i ∈ D, (v i)^2 / s i) *
      (∑ i ∈ D, s i * (∑ p ∈ P, T p * X i p)^2) := by
  let g (i : β) := ∑ p ∈ P, T p * X i p
  let a (i : β) := v i / Real.sqrt (s i)
  let b (i : β) := Real.sqrt (s i) * g i
  have h : ∑ p ∈ P, T p * (∑ i ∈ D, v i * X i p) = ∑ i ∈ D, a i * b i := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hne := (Real.sqrt_pos.mpr (hs i hi)).ne'
    simp only [a,b,← mul_assoc,div_mul_cancel₀ _ hne]
    unfold g
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  have ha : ∑ i ∈ D, (a i)^2 = ∑ i ∈ D, (v i)^2 / s i := by
    refine sum_congr rfl fun i hi => ?_
    simp [a,div_pow,Real.sq_sqrt (hs i hi).le]
  have hb : ∑ i ∈ D, (b i)^2 = ∑ i ∈ D, s i * (∑ p ∈ P, T p * X i p)^2 := by
    refine sum_congr rfl fun i hi => ?_
    simp [b,g,mul_pow,Real.sq_sqrt (hs i hi).le]
  rw [h,← ha,← hb]
  exact sum_mul_sq_le_sq_mul_sq D a b

/-- Empty rows and rough rows need not be disjoint. -/
theorem active (hR : R ⊆ P) (hA : A ⊆ P)
    (hr : ∀ p ∈ R, F p = 1)
    (he : ∀ p ∈ P, p ∉ A → F p = 1 ∧ T p = 1)
    {k : ℝ} (hk : 0 < k)
    (hc : 4 * (∑ p ∈ P, T p * F p) ≤ (R.card : ℝ))
    (ht : ∑ p ∈ P, (T p)^2 ≤ k * R.card) :
    (R.card : ℝ) ≤ 2 * (1+k) * (∑ p ∈ A, (F p)^2) := by
  have h : 4*k*(R.card:ℝ) ≤
      4*k*(∑ p ∈ P, T p * F p) +
      4*k*(1+k)*(∑ p ∈ A, (F p)^2) + ∑ p ∈ P, (T p)^2 := by
    have hcR : (R.card : ℝ) = ∑ p ∈ P, if p ∈ R then (1:ℝ) else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hR,sum_const]
      simp
    have hcA : (∑ p ∈ A, (F p)^2) = ∑ p ∈ P, if p ∈ A then (F p)^2 else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hA]
    rw [hcR,hcA,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    by_cases ha : p ∈ A
    · rw [ite_eq_left ha]
      have hh : (if p ∈ R then (1:ℝ) else 0) ≤ (F p)^2 := by
        split
        · rename_i hpr
          simp [hr p hpr]
        · exact sq_nonneg _
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*k by positivity),
        sq_nonneg (T p + 2*k*F p)]
    · rw [ite_eq_right ha,(he p hp ha).1,(he p hp ha).2]
      split <;> linarith only [hk]
  apply le_of_mul_le_mul_left _ hk
  linarith only [h,ht,mul_le_mul_of_nonneg_left hc hk.le]

/-- Arbitrarily large coefficients may be deleted, at the cost of all rows
touching them. The retained response alone needs a pointwise upper bound. -/
theorem trim {B : Finset α} {u : α → ℝ} {M η : ℝ}
    (hA : A ⊆ P)
    (hT : ∀ p ∈ A, |T p| ≤ M * u p)
    (hF : ∀ p ∈ A, p ∉ B → |T p - F p| ≤ η * u p) :
    ∑ p ∈ A, (T p)^2 ≤ 2 * (∑ p ∈ A, (F p)^2) +
      2*η^2 * (∑ p ∈ P, (u p)^2) + M^2 * (∑ p ∈ B, (u p)^2) := by
  have hsub : (∑ p ∈ A, if p ∈ B then (u p)^2 else 0) ≤ ∑ p ∈ B, (u p)^2 := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => (mem_filter.mp hp).2
    · exact fun _ _ _ => sq_nonneg _
  have hu : (∑ p ∈ A, (u p)^2) ≤ ∑ p ∈ P, (u p)^2 :=
    sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*η^2 by positivity)))
    (mul_le_mul_of_nonneg_left hsub (sq_nonneg M)))
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  split
  · have ht := pow_le_pow_left₀ (abs_nonneg _) (hT p hp) 2
    rw [sq_abs,mul_pow] at ht
    linarith only [ht,sq_nonneg (F p),mul_nonneg (sq_nonneg η) (sq_nonneg (u p))]
  · rename_i h
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hF p hp h) 2
    rw [sq_abs,mul_pow] at ht
    linarith only [ht,sq_nonneg (T p - 2*F p)]

theorem removed {B : Finset α} (hB : B ⊆ P) (u : α → ℝ) :
    (∑ p ∈ B, (u p)^2)^2 ≤ (B.card:ℝ) * (∑ p ∈ P, (u p)^4) := by
  have h : (∑ p ∈ B, (u p)^4) ≤ ∑ p ∈ P, (u p)^4 :=
    sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  have hc := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun p => (u p)^2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro p _
  exact le_of_eq (by ring)

/-- The arithmetic input for the truncation cost is only a count of rows
meeting each deleted column. -/
theorem touch (P : Finset α) (D : Finset β) (X : β → α → Prop)
    (N : ℝ) (g : β → ℝ)
    (h : ∀ i ∈ D, ((P.filter (X i)).card : ℝ) ≤ N*g i) :
    ((P.filter (fun p => ∃ i ∈ D, X i p)).card : ℝ) ≤ N * ∑ i ∈ D, g i := by
  have he : P.filter (fun p => ∃ i ∈ D, X i p) = D.biUnion (fun i => P.filter (X i)) := by
    ext p
    simp only [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hp,i,hi,hx⟩
      exact ⟨i,hi,hp,hx⟩
    · rintro ⟨i,hi,hp,hx⟩
      exact ⟨hp,i,hi,hx⟩
  rw [he,mul_sum]
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s := D) (t := fun i => P.filter (X i)))

end Xinghan.Force
