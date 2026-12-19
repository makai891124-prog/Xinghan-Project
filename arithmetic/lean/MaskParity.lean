import MaskAP

namespace Xinghan.MaskAP
open Finset

noncomputable def clip (x : ℝ) := min 1 (x ^ 2)
theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min zero_le_one (sq_nonneg x)

theorem clip_triangle {u v e : ℝ} (h : e = u + v - 1) :
    1 ≤ 3 * (clip u + clip v + e ^ 2) := by
  have h1 := clip_nonneg u
  have h2 := clip_nonneg v
  by_cases a : 1 ≤ u^2
  · have : clip u = 1 := min_eq_left a
    nlinarith only [h2,this,sq_nonneg e]
  by_cases b : 1 ≤ v^2
  · have : clip v = 1 := min_eq_left b
    nlinarith only [h1,this,sq_nonneg e]
  rw [clip,clip,min_eq_right (le_of_not_ge a),min_eq_right (le_of_not_ge b),h]
  nlinarith only [sq_nonneg (u-v),sq_nonneg (2*u+v-1),sq_nonneg (2*v+u-1)]

variable {ι : Type*}
noncomputable def load (P : Finset ι) (x : ι → ℕ) (i : ℕ) : ℝ :=
  (P.filter (fun r => x r = i)).card

theorem transfer (P : Finset ι) (I : Finset ℕ) (x : ι → ℕ) (u : ℕ → ℝ)
    (s d : ℕ → ℝ) (K : ℝ) (hx : ∀ r ∈ P, x r ∈ I)
    (hs : ∀ i ∈ I, 0 ≤ s i) (hd : ∀ i ∈ I, 0 ≤ d i) (hk : 0 ≤ K)
    (hc : ∀ i ∈ I, load P x i ≤ K * s i + d i) :
    ∑ r ∈ P, clip (u (x r)) ≤ K * (∑ i ∈ I, s i * (u i)^2) + ∑ i ∈ I, d i := by
  calc
    _ = ∑ i ∈ I, load P x i * clip (u i) := by
      simp_rw [load,← nsmul_eq_mul,← sum_const,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_ite_eq, ite_eq_left (hx r hr)]
    _ ≤ _ := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      refine le_trans (mul_le_mul_of_nonneg_right (hc i hi) (clip_nonneg _)) ?_
      rw [add_mul,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (mul_nonneg hk (hs i hi))) (mul_le_of_le_one_right (hd i hi) (min_le_left _ _))

theorem parity (R P : Finset ι) [DecidableEq ι] (I : Finset ℕ)
    (x y : ι → ℕ) (u : ℕ → ℝ) (e : ι → ℝ) (s d : ℕ → ℝ) (K : ℝ)
    (hp : P ⊆ R) (hx : ∀ r ∈ P, x r ∈ I) (hy : ∀ r ∈ P, y r ∈ I)
    (hs : ∀ i ∈ I, 0 ≤ s i) (hd : ∀ i ∈ I, 0 ≤ d i) (hk : 0 ≤ K)
    (hc : ∀ i ∈ I, load P x i ≤ K * s i + d i)
    (hc' : ∀ i ∈ I, load P y i ≤ K * s i + d i)
    (he : ∀ r ∈ P, e r = u (x r) + u (y r) - 1) :
    (R.card : ℝ) ≤ (∑ r ∈ R, if r ∈ P then (-1:ℝ) else 1)
      + 6 * (2 * (K * (∑ i ∈ I, s i * (u i)^2) + ∑ i ∈ I, d i) + ∑ r ∈ P, (e r)^2) := by
  have ha : (∑ r ∈ R, if r ∈ P then (-1:ℝ) else 1) =
      (R.card : ℝ) - 2 * P.card := by
    calc
      _ = ∑ r ∈ R, ((1:ℝ) - 2 * (if r ∈ P then 1 else 0)) := by
        refine sum_congr rfl fun r _ => ?_
        split <;> norm_num
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum,sum_ite_mem,inter_eq_right.mpr hp]
        simp
  have hb := sum_le_sum (s:=P) (fun r hr => clip_triangle (he r hr))
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum,sum_add_distrib,sum_add_distrib] at hb
  have h1 := transfer P I x u s d K hx hs hd hk hc
  have h2 := transfer P I y u s d K hy hs hd hk hc'
  linarith only [ha,hb,h1,h2]

end Xinghan.MaskAP
