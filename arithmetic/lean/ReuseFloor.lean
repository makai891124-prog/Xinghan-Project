import ReuseLimit

namespace Xinghan.Parity
open Finset

theorem integral_cost (R : Finset ℕ) (a : ℕ → ℤ) :
    |∑ p ∈ R, a p| ≤ ∑ p ∈ R, (a p)^2 := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [← sq_abs]
  have h : |a p| = 0 ∨ 1 ≤ |a p| := by have := abs_nonneg (a p); omega
  rcases h with h|h
  · simp [h]
  · nlinarith

/-- With h exceptional rows and a cap b on each integer coefficient, a
balanced certificate of quotient at least 2 must have h*b ≥ 2*b+4. -/
theorem reuse_floor (R : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (a : ℕ → ℤ) (b : ℕ)
    (h : (∑ p ∈ R.filter P, a p) = -(∑ p ∈ R, a p))
    (ha : ∀ p ∈ R.filter P, |a p| ≤ (b:ℤ))
    (hp : 0 < ∑ p ∈ R, (a p)^2)
    (he : 2 * (∑ p ∈ R, (a p)^2) ≤ (∑ p ∈ R, a p)^2) :
    2*b + 4 ≤ (R.filter P).card * b := by
  let T := R.filter P
  let s := |∑ p ∈ R, a p|
  let k : ℤ := T.card
  have hs : 0 < s := by
    have hne : (∑ p ∈ R, a p) ≠ 0 := by
      intro hz
      rw [hz] at he
      norm_num at he
      omega
    exact abs_pos.mpr hne
  have hx : |∑ p ∈ T, a p| = s := by unfold T; rw [h,abs_neg]
  have hcap : s ≤ k*b := by
    rw [← hx]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [T,k] using sum_le_sum (s:=R.filter P) ha
  have hk : 0 < k := pos_of_mul_pos_left (hs.trans_le hcap) (by positivity)
  have hy : (∑ p ∈ R \ T, a p) = 2*(∑ p ∈ R, a p) := by
    have e := sum_sdiff (show T ⊆ R from filter_subset _ _) (f:=a)
    change (∑ p ∈ T, a p) = _ at h
    linarith
  have hc : s^2 ≤ k * (∑ p ∈ T, (a p)^2) := by
    rw [← hx,sq_abs]
    simpa [k] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℤ)) a
  have hrest : 2*s ≤ ∑ p ∈ R \ T, (a p)^2 := by
    have e := integral_cost (R \ T) a
    rwa [hy,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at e
  have heq := sum_sdiff (show T ⊆ R from filter_subset _ _) (f:=fun p => (a p)^2)
  have hnorm : 2 * ((∑ p ∈ T, (a p)^2) + 2*s) ≤ s^2 := by
    unfold s at *
    rw [sq_abs]
    linarith only [he,hrest,heq]
  have hmain : 4*k ≤ (k-2)*s := by
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [mul_le_mul_of_nonneg_left hnorm hk.le,hc]
  have hk' : 0 < k-2 := pos_of_mul_pos_left ((by positivity : 0 < 4*k).trans_le hmain) hs.le
  have hfinal : 2*(b:ℤ) + 4 ≤ k*b := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [hmain, mul_le_mul_of_nonneg_left hcap hk'.le]
  unfold k T at hfinal
  exact_mod_cast hfinal

/-- Integer sharpness for the mass model. Each of the h exceptional
positions has magnitude b and the remaining 2hb positions magnitude 1.
Realizability by rows is separate and must be checked for each design. -/
theorem flat_iff (h b : ℕ) (hh : 0 < h) (hb : 0 < b) :
    2 * (h*b^2+2*h*b) ≤ (h*b)^2 ↔ 2*b+4 ≤ h*b := by
  have e : 2 * (h*b^2+2*h*b) = h*b*(2*b+4) := by ring
  rw [e,sq]
  exact mul_le_mul_iff_right₀ (by positivity : 0 < h*b)

end Xinghan.Parity
