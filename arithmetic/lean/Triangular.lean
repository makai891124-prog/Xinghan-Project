import Mathlib

namespace Xinghan.Triangular
open Finset

variable {ι : Type*}

theorem midpoint (r m c x : ℝ) (hl : -m ≤ c) (hu : c ≤ 2*r-m) :
    (r-m)*x - r*|x| ≤ c*x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith only [mul_le_mul_of_nonneg_right hl h]
  · rw [abs_of_nonpos h]
    linarith only [mul_le_mul_of_nonpos_right hu h]

theorem weighted_pair (K f g x y : ℝ) (hr : 0 ≤ K) (hf : 0 < f) (hg : 0 < g) :
    2*(K*x*y) ≤ x^2/f*(K*g) + y^2/g*(K*f) := by
  have hs := mul_nonneg hr (sq_nonneg (x*g-y*f))
  field_simp
  linarith only [hs]

noncomputable def quad (S : Finset ι) (K : ι → ι → ℝ) (x : ι → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, K i j * x i * x j

theorem weighted_sum (S : Finset ι) (K : ι → ι → ℝ) (f w x : ι → ℝ)
    (symm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i)
    (nn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (pf : ∀ i ∈ S, 0 < f i)
    (bound : ∀ i ∈ S, ∑ j ∈ S, K i j*f j ≤ w i * f i) :
    quad S K x ≤ ∑ i ∈ S, w i * (x i)^2 := by
  let T := fun i j => (x i)^2 / f i * (K i j * f j)
  have cost : ∑ i ∈ S, ∑ j ∈ S, T i j ≤ ∑ i ∈ S, w i * (x i)^2 := by
    refine sum_le_sum fun i hi => ?_
    simp only [T, ← mul_sum]
    have h := pf i hi
    apply le_trans (mul_le_mul_of_nonneg_left (bound i hi) (by positivity : 0 ≤ (x i)^2/f i))
    field_simp
    exact le_rfl
  have h : 2*quad S K x ≤ ∑ i ∈ S, ∑ j ∈ S, (T i j + T j i) := by
    simp only [quad, mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    simp only [T, symm j hj i hi]
    exact weighted_pair _ _ _ _ _ (nn i hi j hj) (pf i hi) (pf j hj)
  simp only [sum_add_distrib] at h
  have eq : (∑ i ∈ S, ∑ j ∈ S, T j i) = ∑ i ∈ S, ∑ j ∈ S, T i j := sum_comm
  linarith only [h, cost, eq]

theorem signed_bound (S : Finset ι) (K E : ι → ι → ℝ) (w d x y z : ι → ℝ)
    (rho : quad S K x ≤ ∑ i ∈ S, w i * (x i)^2)
    (psd : 0 ≤ quad S E y + ∑ i ∈ S, (d i-w i) * (y i)^2)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hd : ∀ i ∈ S, w i ≤ d i)
    (hx : ∀ i ∈ S, (x i)^2 ≤ z i)
    (hy : ∀ i ∈ S, (y i)^2 ≤ z i) :
    0 ≤ (∑ i ∈ S, d i * z i) + quad S E y - quad S K x := by
  have h : (∑ i ∈ S, w i * (x i)^2) + (∑ i ∈ S, (d i-w i)*(y i)^2) ≤
      ∑ i ∈ S, d i * z i := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (hx i hi) (hw i hi),
      mul_le_mul_of_nonneg_left (hy i hi) (sub_nonneg.mpr (hd i hi))]
  linarith only [h,psd,rho]

theorem pivot (p x y z : ℝ) (hp : 0 < p) (hs : 0 ≤ z - y^2/p) :
    0 ≤ p*x^2 + 2*x*y + z := by
  have h := (div_le_iff₀ hp).mp (sub_nonneg.mp hs)
  apply nonneg_of_mul_nonneg_right _ hp
  linarith only [h,sq_nonneg (p*x+y)]

theorem round_bound (S : Finset ι) (x : ι → ℝ) (A : ι → ι → ℝ)
    (ha : ∀ i ∈ S, ∀ j ∈ S, |A i j| ≤ 1) :
    quad S A x ≤ (S.card:ℝ) * ∑ i ∈ S, (x i)^2 := by
  have h : 2*quad S A x ≤ ∑ i ∈ S, ∑ j ∈ S, ((x i)^2 + (x j)^2) := by
    simp only [quad, mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have hab := mul_le_mul_of_nonneg_right (ha i hi j hj) (abs_nonneg (x i * x j))
    rw [← abs_mul, ← mul_assoc, one_mul] at hab
    linarith only [le_trans (le_abs_self _) hab, sq_nonneg (|x i|-|x j|),
      sq_abs (x i),sq_abs (x j), abs_mul (x i) (x j)]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
  linarith only [h]

theorem empty_charge (l h u : ℝ) :
    (0.818*l+0.188*h+0.0001*u)^2 ≤ 0.85*l^2+0.17*h^2+0.001*u^2 := by
  have b : (0.818:ℝ)^2/0.85+0.188^2/0.17+0.0001^2/0.001 ≤ 1 := by norm_num
  have hn : 0 ≤ 0.85*l^2+0.17*h^2+0.001*u^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right b hn,
    sq_nonneg (0.818*0.17*h-0.188*0.85*l),
    sq_nonneg (0.818*0.001*u-0.0001*0.85*l),
    sq_nonneg (0.188*0.001*u-0.0001*0.17*h)]

theorem keep_gap (l h u t e : ℝ)
    (he : 0.9999*(l^2+h^2) + 0.007*u^2 + 0.135*t^2 - 0.664*h*t -
      (0.818*l+0.188*h+0.0001*u)^2 ≤ e) :
    0.004*(l^2+h^2+u^2) ≤ e := by
  linarith only [he, empty_charge l h u, sq_nonneg (0.824*h-0.332*t),
    sq_nonneg l, sq_nonneg h, sq_nonneg u, sq_nonneg t]

end Xinghan.Triangular
