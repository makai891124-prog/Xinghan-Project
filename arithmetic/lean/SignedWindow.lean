import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Xinghan.SignedWindow

open Finset

variable {ι : Type*}

/-- On odd parity inputs, a folded divisor sum equals the prime indicator.
On even parity inputs only the indicator is required to vanish. -/
theorem indicator (v b y : ℝ) (odd : v = -1 ∧ y = b ∨ v = 1 ∧ y = 0) :
    (1-v)*b = 2*y := by
  rcases odd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

theorem signed_window (s : Finset ι) (b v y : ι → ℝ) (σ : ℝ)
    (hσ : σ^2 = 1) (eq : ∀ i ∈ s, (1 - v i) * b i = 2 * y i) :
    σ * (∑ i ∈ s, b i * (σ * v i)) = (∑ i ∈ s, b i) - 2 * (∑ i ∈ s, y i) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  calc
    σ * (b i * (σ * v i)) = σ^2 * (v i * b i) := by ring
    _ = b i - 2*y i := by rw [hσ]; linarith [eq i hi]

/-- The weights b need not be positive. The aggregate denominator must be. -/
theorem ratio {B C T σ r : ℝ} (hB : 0 < B)
    (eq : σ * C = B - 2*T) (pos : 0 ≤ T) (low : 2*T ≤ r*B) :
    1-r ≤ σ * (C/B) ∧ σ * (C/B) ≤ 1 := by
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ hB).2 (by linarith), (div_le_iff₀ hB).2 (by linarith)⟩

/-- Uniform estimates over subsets permit discarding prefixes of small total mass. -/
theorem discard (s : Finset ι) (m b : ι → ℝ) (c t : ℝ)
    (h : ∀ u ⊆ s, c * (∑ i ∈ u, m i) - t ≤ ∑ i ∈ u, b i)
    (hc : 0 < c) :
    (∑ i ∈ s with b i < c*m i/2, m i) ≤ 2*t/c := by
  classical
  let u := s.filter (fun i => b i < c*m i/2)
  have hu : u ⊆ s := filter_subset _ _
  have upper : (∑ i ∈ u, b i) ≤ c * (∑ i ∈ u, m i) / 2 := by
    rw [mul_sum, sum_div]
    refine sum_le_sum ?_
    intro i hi
    exact ((mem_filter.mp hi).2).le
  apply (le_div_iff₀ hc).2
  change (∑ i ∈ u, m i) * c ≤ _
  linarith [h u hu]

theorem opposite_ranges {C D r : ℝ}
    (a : 1-r ≤ (-1) * C) (b : 1-r ≤ (1:ℝ) * D) :
    2-2*r ≤ D-C := by linarith

end Xinghan.SignedWindow

#print axioms Xinghan.SignedWindow.indicator
#print axioms Xinghan.SignedWindow.signed_window
#print axioms Xinghan.SignedWindow.ratio
#print axioms Xinghan.SignedWindow.discard
#print axioms Xinghan.SignedWindow.opposite_ranges