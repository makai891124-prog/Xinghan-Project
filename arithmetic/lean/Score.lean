import Mathlib

namespace Xinghan.Score

open Finset

variable {ι κ : Type*}

noncomputable def debit (a : ℝ) := min 1 (max 0 (-a))

theorem debit_bounds (a : ℝ) : 0 ≤ debit a ∧ debit a ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem covered (s : Finset ι) (w : ι → ℝ) :
    1 - |1 + ∑ i ∈ s, w i| ≤ ∑ i ∈ s, debit (w i) := by
  by_cases h : ∀ i ∈ s, -w i ≤ 1
  · have h₁ : ∑ i ∈ s, -w i ≤ ∑ i ∈ s, debit (w i) :=
      sum_le_sum (fun i hi => le_min (h i hi) (le_max_right _ _))
    rw [sum_neg_distrib] at h₁
    linarith only [h₁, le_abs_self (1 + ∑ i ∈ s, w i)]
  · push Not at h
    obtain ⟨i,hi,hbad⟩ := h
    have h₁ := single_le_sum (f := fun j => debit (w j)) (fun j _ => (debit_bounds _).1) hi
    have h₂ : 1 ≤ debit (w i) := le_min le_rfl (hbad.le.trans (le_max_right _ _))
    linarith only [h₁,h₂,abs_nonneg (1 + ∑ i ∈ s, w i)]

theorem three_signs (s : Finset ι) (w : ι → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hs : (s.card : ℝ)*ε < 0.00009)
    (cost : 1.0001 < ∑ i ∈ s, debit (w i))
    (err : |1 + ∑ i ∈ s, w i| ≤ 0.00001) :
    (∃ i ∈ s, ε < w i) ∧
    (∃ j ∈ s, ∃ k ∈ s, j ≠ k ∧ w j < -ε ∧ w k < -ε) := by
  classical
  have upper : ∀ i, -ε ≤ w i → debit (w i) ≤ ε :=
    fun i hi => min_le_of_right_le (max_le hε.le (by linarith only [hi]))
  constructor
  · by_contra! h
    have bound : ∑ i ∈ s, (debit (w i) + w i) ≤ ∑ _i ∈ s, ε := by
      refine sum_le_sum fun i hi => ?_
      have h₁ : max 0 (-w i) ≤ ε - w i :=
        max_le (sub_nonneg.mpr (h i hi)) (by linarith only [hε])
      linarith only [show debit (w i) ≤ ε - w i from min_le_of_right_le h₁]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at bound
    linarith only [bound,hs,cost,(abs_le.mp err).1]
  · obtain ⟨j,hj,hneg⟩ : ∃ j ∈ s, w j < -ε := by
      by_contra! h
      have hn : ∑ i ∈ s, debit (w i) ≤ ∑ _i ∈ s, ε :=
        sum_le_sum (fun i hi => upper i (h i hi))
      rw [sum_const,nsmul_eq_mul] at hn
      linarith only [hn,cost,hs]
    by_contra! h
    have hn : ∑ i ∈ s.erase j, debit (w i) ≤ ∑ _i ∈ s.erase j, ε := by
      refine sum_le_sum fun i hi => upper i ?_
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      exact h j hj i hi' (Ne.symm hne) hneg
    rw [sum_const,nsmul_eq_mul] at hn
    have hcard : ((s.erase j).card : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast card_le_card (erase_subset j s)
    linarith only [hn,hs,cost,sum_erase_add _ (fun i => debit (w i)) hj,
      (debit_bounds (w j)).2,mul_le_mul_of_nonneg_right hcard hε.le]

theorem score_min (g r J : ℝ)
    (hJ : 6.419 ≤ J) (hr : 0 ≤ r) (hg : 1+r ≤ g) :
    7.395 ≤ g + 0.997*(J-r) := by
  linarith only [hJ,hr,hg]

theorem lift_score (s : Finset ι) (t : Finset κ)
    (m : ι → ℝ) (x : κ → ι → ℝ) (Q : ι → ℝ) (u R : κ → ℝ)
    (hu : ∀ j ∈ t, 0 ≤ u j) (hv : ∀ j ∈ t, u j ≤ 1)
    (hr : ∀ j ∈ t, 0 ≤ R j)
    (h : ∀ j ∈ t, 7.395 * (∑ i ∈ s, m i * x j i) ≤
        (∑ i ∈ s, m i * Q i * x j i) + R j) :
    7.395 * (∑ i ∈ s, m i * (∑ j ∈ t, u j * x j i)) ≤
        (∑ i ∈ s, m i * Q i * (∑ j ∈ t, u j * x j i)) + ∑ j ∈ t, R j := by
  have h' : ∑ j ∈ t, (7.395 * ∑ i ∈ s, u j * (m i * x j i)) ≤
      ∑ j ∈ t, ((∑ i ∈ s, u j * (m i * Q i * x j i)) + R j) := by
    refine sum_le_sum fun j hj => ?_
    rw [← mul_sum,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (h j hj) (hu j hj),
      mul_le_of_le_one_left (hr j hj) (hv j hj)]
  rw [← mul_sum,sum_add_distrib,sum_comm (s:=t),sum_comm (s:=t)] at h'
  simp only [mul_sum]
  simpa only [mul_sum,mul_comm,mul_left_comm,mul_assoc] using h'

theorem force_rows (s : Finset ι) (m Q P B : ι → ℝ)
    (mass : 0.870 ≤ ∑ i ∈ s, m i * P i)
    (score : 7.395 * (∑ i ∈ s, m i * P i) ≤ (∑ i ∈ s, m i * Q i * P i) + 0.0001)
    (avg : ∑ i ∈ s, m i * Q i ≤ 6.424)
    (exc : ∀ i ∈ s, m i * Q i * P i ≤
      1.0001*(m i * Q i) + (56 * 2^55 : ℝ) * B i) :
    1 / 10^21 + 1 / 10^24 < ∑ i ∈ s, B i := by
  have h := sum_le_sum exc
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  linarith only [h,mass,score,avg]

theorem weighted_schur (s : Finset ι) (K : ι → ι → ℝ) (w x : ι → ℝ) (L : ℝ)
    (hs : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hw : ∀ i ∈ s, 0 < w i)
    (row : ∀ i ∈ s, ∑ j ∈ s, K i j * w j ≤ L*w i) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * x i * x j ≤ L * ∑ i ∈ s, (x i)^2 := by
  let V := fun i j => K i j * w j * ((x i)^2/w i)
  have hpair : ∀ i ∈ s, ∀ j ∈ s, 2 * (K i j * x i * x j) ≤ V i j + V j i := by
    intro i hi j hj
    have hi' := hw i hi
    have hj' := hw j hj
    dsimp [V]
    rw [← hs i hi j hj]
    field_simp
    linarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (w i * x j - w j * x i))]
  have hsum := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) (hpair i hi)
  have hV : ∑ i ∈ s, ∑ j ∈ s, V i j ≤ L * ∑ i ∈ s, (x i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    dsimp [V]
    rw [← sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (row i hi)
      (div_nonneg (sq_nonneg _) (hw i hi).le))
    have := hw i hi
    exact le_of_eq (by field_simp)
  have ht : ∑ i ∈ s, ∑ j ∈ s, V j i = ∑ i ∈ s, ∑ j ∈ s, V i j := sum_comm
  simp only [← mul_sum,sum_add_distrib] at hsum
  linarith only [hsum,hV,ht]

theorem delete_cost (x u v z e : ℝ)
    (base : 0.0019*(x^2+u^2) ≤ e+v+z)
    (bound : v + z ≤ 0.001725*(x^2+u^2)) :
    0.000175*(x^2+u^2) ≤ e := by
  linarith only [base,bound]

theorem cover_cost (x u : ℝ) :
    (3.67*x+(3.67*0.807+7.78)*u)^2 ≤ 130*(x^2+u^2) := by
  linarith only [sq_nonneg ((3.67*0.807+7.78)*x-3.67*u),sq_nonneg x,sq_nonneg u]

theorem vertex_cost (x u : ℝ) :
    (2.53*x+(2.53*0.807+4.92)*u)^2 ≤ 55*(x^2+u^2) := by
  linarith only [sq_nonneg ((2.53*0.807+4.92)*x-2.53*u),sq_nonneg x,sq_nonneg u]

theorem edge_cost (x u : ℝ) :
    (0.571*3.67*x+(0.571*(3.67*0.807+6.03)+2.84)*u)^2 ≤ 69*(x^2+u^2) := by
  linarith only [sq_nonneg ((0.571*(3.67*0.807+6.03)+2.84)*x-0.571*3.67*u),
    sq_nonneg x,sq_nonneg u]

end Xinghan.Score

#print axioms Xinghan.Score.debit_bounds
#print axioms Xinghan.Score.covered
#print axioms Xinghan.Score.three_signs
#print axioms Xinghan.Score.score_min
#print axioms Xinghan.Score.lift_score
#print axioms Xinghan.Score.force_rows
#print axioms Xinghan.Score.weighted_schur
#print axioms Xinghan.Score.delete_cost
#print axioms Xinghan.Score.cover_cost
#print axioms Xinghan.Score.vertex_cost
#print axioms Xinghan.Score.edge_cost
