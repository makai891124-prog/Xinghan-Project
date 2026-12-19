import Mathlib
namespace Xinghan.MaskLift
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def energy (I : Finset ℕ) (x : ℕ → ℝ) := ∑ i ∈ I, x i ^ 2
theorem pos (I : Finset ℕ) (x : ℕ → ℝ) : 0 ≤ energy I x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem loss (I D : Finset ℕ) (hD : D ⊆ I) (x z : ℕ → ℝ)
    (h : ∀ j ∈ D, x j = 0)
    (hz : ∑ i ∈ I, x i * z i = energy I z)
    (δ : ℝ) (du : δ ≤ 1)
    (mass : δ/2 * energy I z ≤ energy D z) :
    energy I z ≤ (1-δ/2) * energy I x := by
  have iz : (∑ i ∈ I \ D, x i * z i) = energy I z := by
    have hh : ∑ i ∈ D, x i * z i = 0 := sum_eq_zero fun i hi => by rw [h i hi,zero_mul]
    have k := sum_sdiff hD (f := fun i => x i * z i)
    rw [hh,add_zero,hz] at k
    exact k
  have b1 : energy (I \ D) z ≤ (1-δ/2) * energy I z := by
    have eq : energy (I \ D) z + energy D z = energy I z := sum_sdiff hD
    linarith
  have b2 : energy (I \ D) x ≤ energy I x :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => sq_nonneg (x i))
  have cs := sum_mul_sq_le_sq_mul_sq (I \ D) x z
  rw [iz] at cs
  change energy I z ^ 2 ≤ energy (I \ D) x * energy (I \ D) z at cs
  rcases (pos I z).eq_or_lt with eq | ne
  · rw [← eq]
    exact mul_nonneg (by linarith) (pos I x)
  apply le_of_mul_le_mul_right _ ne
  calc
    _ = energy I z ^ 2 := by ring
    _ ≤ _ := cs
    _ ≤ energy I x * ((1-δ/2)*energy I z) :=
        mul_le_mul b2 b1 (pos _ _) (pos _ _)
    _ = _ := by ring

theorem keep (I D : Finset ℕ) (hD : D ⊆ I) (x z : ℕ → ℝ)
    (h : ∀ j ∈ D, x j = 0)
    (hz : ∑ i ∈ I, x i * z i = energy I z)
    (δ E : ℝ) (du : δ ≤ 1)
    (mass : δ/2 * energy I z ≤ energy D z)
    (high : (energy I x - energy I z)/2 ≤ E) :
    δ/4 * energy I x ≤ E := by
  linarith only [loss I D hD x z h hz δ du mass,high]

theorem lift (α δ K X Y E : ℝ)
    (a0 : 0 < α) (a1 : α ≤ 1) (d0 : 0 < δ) (d1 : δ ≤ 1)
    (k0 : 1 ≤ K) (y0 : 0 ≤ Y) (e0 : 0 ≤ E)
    (old : α * X ≤ 2 * E + 2*K*Y)
    (new : δ/4 * Y ≤ E) :
    α * δ / (6+8*K) * (X+Y) ≤ E := by
  have hk : 0 < 6+8*K := by linarith
  have p : δ*Y ≤ 4*E := by linarith
  have q : α*δ*Y ≤ 4*E := by nlinarith [mul_nonneg d0.le y0]
  have r := mul_le_mul_of_nonneg_left p (by linarith : 0 ≤ 2*K)
  have s := mul_le_mul_of_nonneg_left old d0.le
  rw [div_mul_eq_mul_div,div_le_iff₀ hk]
  nlinarith only [r,s,q,mul_le_mul_of_nonneg_right d1 e0,e0]

theorem disturbance (I : Finset ℕ) (x y : ℕ → ℝ) :
    energy I x ≤ 2 * energy I (x+y) + 2 * energy I y := by
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x i + 2*y i)]

end
end Xinghan.MaskLift
