import Mathlib

namespace Xinghan.Upgrade
open Finset
variable {ι : Type*}

/-- With identical initial data the probabilities u,v,p of reporting
left, reporting right and purchasing the new test cannot depend on truth. -/
theorem ticket {a b u v p c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (h : u+v+p=1) :
    min (min a b) (c*(a+b)) ≤ u*b + v*a + c*(p*(a+b)) := by
  let m := min (min a b) (c*(a+b))
  have hb : m ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have ha : m ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hc : m ≤ c*(a+b) := min_le_right _ _
  change m ≤ _
  calc
    m = (u+v+p)*m := by rw [h,one_mul]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hb hu,mul_le_mul_of_nonneg_left ha hv,
        mul_le_mul_of_nonneg_left hc hp]

theorem decision (a b c : ℝ) : ∃ u v p : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ p ∧ u+v+p=1 ∧
    u*b + v*a + c*(p*(a+b)) = min (min a b) (c*(a+b)) := by
  rcases le_total (min a b) (c*(a+b)) with h|h
  · rw [min_eq_left h]
    rcases le_total a b with h|h
    · exact ⟨0,1,0,by simp [min_eq_left h]⟩
    · exact ⟨1,0,0,by simp [min_eq_right h]⟩
  · exact ⟨0,0,1,by simp [min_eq_right h]⟩

theorem half (a b : ℝ) : min (min a b) (1/2*(a+b)) = min a b := by
  apply min_eq_left
  linarith [min_le_left a b, min_le_right a b]

theorem trade (S : Finset ι) (a b u v p : ι → ℝ) (price : ℝ)
    (h : ∀ i ∈ S, 0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ p i ∧ u i + v i + p i = 1) :
    ∑ i ∈ S, min (min (a i) (b i)) (price*(a i+b i)) ≤
    (∑ i ∈ S, (u i*b i+v i*a i)) + price * ∑ i ∈ S, p i*(a i+b i) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hu,hv,hp,hp'⟩ := h i hi
  exact ticket hu hv hp hp'

theorem two_for_one (S : Finset ι) (a b u v p : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ u i ∧ 0 ≤ v i ∧ 0 ≤ p i ∧ u i + v i + p i = 1) :
    2*(∑ i ∈ S, min (a i) (b i)) ≤
    2*(∑ i ∈ S, (u i*b i+v i*a i)) + ∑ i ∈ S, p i*(a i+b i) := by
  have ht := trade S a b u v p (1/2) h
  simp only [half] at ht
  linarith

theorem must_pay {a b u v p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v+p=1) (hz : u*b + v*a = 0) :
    p = 1 := by
  have hh := mul_nonneg hu hb.le
  have hj := mul_nonneg hv ha.le
  have ua := (mul_eq_zero.mp (show u*b = 0 by linarith)).resolve_right hb.ne'
  have va := (mul_eq_zero.mp (show v*a = 0 by linarith)).resolve_right ha.ne'
  linarith

end Xinghan.Upgrade
