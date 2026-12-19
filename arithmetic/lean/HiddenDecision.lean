import Mathlib

namespace Xinghan.HiddenDecision
open Finset
set_option maxHeartbeats 600000
variable {ι : Type*}

theorem selected_loss (s : Finset ι) (m j : ι → ℝ) (e : ℝ)
    (h : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, m i) ≤ (∑ i ∈ t, j i) + e) :
    ∑ i ∈ s, max (m i-j i) 0 ≤ e := by
  classical
  let t := s.filter (fun i => j i ≤ m i)
  have q := h t (filter_subset _ _)
  have h' : (∑ i ∈ s, max (m i-j i) 0) = ∑ i ∈ t, (m i-j i) := by
    unfold t
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : j i ≤ m i
    · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  rw [h',sum_sub_distrib]
  linarith

theorem pair_by_leaf (s : Finset ι) (m j k a b : ι → ℝ) (e B : ℝ)
    (hj : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, m i) ≤ (∑ i ∈ t, j i) + e)
    (hk : ∀ t : Finset ι, t ⊆ s → (∑ i ∈ t, m i) ≤ (∑ i ∈ t, k i) + e)
    (ha : ∀ i ∈ s, j i ≤ B*a i)
    (hb : ∀ i ∈ s, k i ≤ B*b i) :
    (∑ i ∈ s, m i) - 2*e ≤ B * ∑ i ∈ s, min (a i) (b i) := by
  have p := selected_loss s m j e hj
  have q := selected_loss s m k e hk
  have h : (∑ i ∈ s, m i) ≤ ∑ i ∈ s,
      (B * min (a i) (b i) + max (m i-j i) 0 + max (m i-k i) 0) := by
    refine sum_le_sum fun i hi => ?_
    rcases le_total (a i) (b i) with w|w
    · rw [min_eq_left w]
      linarith [ha i hi, le_max_left (m i-j i) (0:ℝ), le_max_right (m i-k i) (0:ℝ)]
    · rw [min_eq_right w]
      linarith [hb i hi, le_max_left (m i-k i) (0:ℝ), le_max_right (m i-j i) (0:ℝ)]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at h
  linarith

theorem leaf_risk (a b A B R : ℝ) (p : Bool)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : 0 < A) (hB : 0 < B) (hAR : A ≤ R) (hBR : B ≤ R) :
    min a b ≤ R*(if p then a/A else b/B) := by
  cases p
  · simp only [Bool.false_eq_true,↓reduceIte]
    exact (min_le_right _ _).trans (by
      rw [← mul_div_assoc, le_div_iff₀ hB, mul_comm b]
      exact mul_le_mul_of_nonneg_right hBR hb)
  · simp only [↓reduceIte]
    exact (min_le_left _ _).trans (by
      rw [← mul_div_assoc, le_div_iff₀ hA, mul_comm a]
      exact mul_le_mul_of_nonneg_right hAR ha)

theorem risk (s : Finset ι) (a b : ι → ℝ) (p : ι → Bool) (A B R c : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hA : 0 < A) (hB : 0 < B) (hAR : A ≤ R) (hBR : B ≤ R)
    (h : c ≤ ∑ i ∈ s, min (a i) (b i)) :
    c / (2*R) ≤ (∑ i ∈ s, if p i then a i/A else b i/B) / 2 := by
  have hR := hA.trans_le hAR
  have w : c ≤ ∑ i ∈ s, R*(if p i then a i/A else b i/B) :=
    h.trans (sum_le_sum fun i hi =>
      leaf_risk _ _ _ _ _ (p i) (ha i hi) (hb i hi) hA hB hAR hBR)
  rw [← mul_sum] at w
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem opposite (f g : ℝ) (h : f = -g) (u : g^2 = 1) (x : ℝ) :
    2 ≤ (f-x)^2 + (g-x)^2 := by
  rw [h]
  nlinarith [sq_nonneg x]

theorem lift_mod (D m p q a b : ℤ) (hm : IsCoprime D m)
    (h : p-q = D*(b-a)) (w : m ∣ p-q) :
    ∃ z : ℤ, b-a = m*z ∧ p-q = D*m*z := by
  rw [h] at w
  obtain ⟨z,hz⟩ := hm.symm.dvd_of_dvd_mul_left w
  exact ⟨z,hz,by rw [h,hz,mul_assoc]⟩

end Xinghan.HiddenDecision
