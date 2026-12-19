import UnitCharacters
open Finset ComplexConjugate
namespace Xinghan.Dilate
variable {n : ℕ} [NeZero n]
open scoped Classical

noncomputable def errorTerm (P R B : Finset (G n)) :=
  ∑ χ ∈ (univ : Finset (Ch n)).erase 1, conj (ft P χ) * ft B χ * ft R χ

theorem err_identity (P R B : Finset (G n)) :
    errorTerm P R B = ((n.totient : ℂ) * (∑ a ∈ B, (hits P R a : ℂ))) -
      P.card * B.card * R.card := by
  have h := correlation P R B
  rw [← add_sum_erase _ _ (mem_univ 1),ft_one,ft_one,ft_one] at h
  simp only [map_natCast] at h
  exact eq_sub_of_add_eq' h

def bounded (P : Finset (G n)) (M : ℝ) :=
  0 ≤ M ∧ ∀ χ : Ch n, χ ≠ 1 → ‖ft P χ‖ ≤ M

theorem err_bound (P R B : Finset (G n)) {M : ℝ} (hp : bounded P M) :
    ‖errorTerm P R B‖^2 ≤ M^2 * ((n.totient : ℝ) * B.card) *
        ((n.totient : ℝ) * R.card) := by
  have h : ‖errorTerm P R B‖ ≤ M * ∑ χ : Ch n, ‖ft B χ‖ * ‖ft R χ‖ := by
    unfold errorTerm
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 1 univ)
      (fun i _ _ => mul_nonneg hp.1 (by positivity)))
    exact sum_le_sum fun i hi => by
      rw [norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp.2 i (mem_erase.mp hi).1) (by positivity)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow,mul_assoc,← parseval B,← parseval R]
  exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem thin_cost (P R B : Finset (G n)) {M : ℝ} (hp : bounded P M)
    (hr : R.Nonempty)
    (h : ∀ a ∈ B, 2 * n.totient * hits P R a ≤ P.card * R.card) :
    (P.card:ℝ)^2 * R.card * B.card ≤ 4*M^2*(n.totient:ℝ)^2 := by
  have ht : (2:ℝ)*n.totient*(∑ a ∈ B, (hits P R a : ℝ)) ≤
      (P.card:ℝ)*B.card*R.card := by
    rw [mul_sum,mul_right_comm,mul_comm _ (B.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun a ha => by exact_mod_cast h a ha
  have hl : (P.card:ℝ)*B.card*R.card ≤ 2*‖errorTerm P R B‖ := by
    let X : ℝ := (n.totient:ℝ)*(∑ a ∈ B, (hits P R a : ℝ)) - P.card * B.card * R.card
    have hx : errorTerm P R B = (X:ℂ) := by rw [err_identity]; simp [X]
    rw [hx,Complex.norm_real,Real.norm_eq_abs]
    have e := neg_le_abs X
    unfold X at *
    linarith only [e,ht]
  rcases B.eq_empty_or_nonempty with he|hb
  · subst B
    simp only [card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hb' : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have hr' : 0 < (R.card:ℝ) := by exact_mod_cast card_pos.mpr hr
  apply le_of_mul_le_mul_right _ (mul_pos hb' hr')
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  linarith only [hs,err_bound P R B hp]

end Xinghan.Dilate
