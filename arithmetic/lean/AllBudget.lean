import Mathlib

namespace Xinghan.InfiniteRows
open Finset
open scoped Classical

/-- A useful way to choose one move against infinitely many future tests.
The budget is certified on every finite subset, without choosing a horizon. -/
def Budget (n : ℕ) (P : ℕ → ℝ) := ∀ S : Finset ℕ, (∀ i ∈ S, n ≤ i) →
  ∑ i ∈ S, P i ≤ 1

variable {α : Type} {n : ℕ} {P : ℕ → ℝ} {Q : α → ℕ → ℝ}

theorem budget_one (b : Budget n P) : P n ≤ 1 := by
  simpa using b {n} (by simp)

theorem infinite_choice (A : Finset α) (p : A.Nonempty)
    (b : Budget n P) (u : ∀ a i, 0 ≤ Q a i)
    (v : ∀ i, n < i → ∑ a ∈ A, Q a i ≤ (A.card:ℝ) * P i) :
    ∃ a ∈ A, Budget (n+1) (Q a) := by
  by_contra! z
  have bad : ∀ a ∈ A, ∃ S : Finset ℕ, (∀ i ∈ S, n+1 ≤ i) ∧ 1 < ∑ i ∈ S, Q a i := by
    intro a ha
    have k := z a ha
    unfold Budget at k
    push Not at k
    exact k
  choose! C hC lC using bad
  let S := A.biUnion C
  have d : ∀ i ∈ S, n+1 ≤ i := by
    intro i hi
    obtain ⟨a,e,k⟩ := mem_biUnion.mp hi
    exact hC a e i k
  have lo : (A.card:ℝ) < ∑ a ∈ A, ∑ i ∈ S, Q a i := by
    rw [show (A.card:ℝ) = ∑ _a ∈ A, (1:ℝ) by simp]
    apply sum_lt_sum_of_nonempty p
    intro a ha
    exact (lC a ha).trans_le (sum_le_sum_of_subset_of_nonneg
      (show C a ⊆ S from fun i h => mem_biUnion.mpr ⟨a,ha,h⟩)
      (fun i _ _ => u a i))
  rw [sum_comm] at lo
  have hi := sum_le_sum (s:=S) (fun i hi => v i (d i hi))
  rw [←mul_sum] at hi
  exact lo.not_ge (hi.trans (mul_le_of_le_one_right (by positivity) (b _ (fun i h => by
    have := d i h
    omega))))

/-- A per-row bound computed with the entire candidate list.
It remains valid after past choices remove options. -/
theorem shrink {k h d j : ℕ} {a b : ℝ} (pos : 0 < k) (size : k ≤ d)
    (cap : j ≤ h) (u : 0 ≤ b)
    (m : ((k:ℝ)+h)*b ≤ (k:ℝ)*a) : ((d:ℝ)+j)*b ≤ (d:ℝ)*a := by
  have e : (k:ℝ) ≤ d := by exact_mod_cast size
  have t : (j:ℝ) ≤ h := by exact_mod_cast cap
  have f : (0:ℝ) < k := by exact_mod_cast pos
  have g : b ≤ a := by
    apply le_of_mul_le_mul_left _ f
    exact le_trans (mul_le_mul_of_nonneg_right
      (show (k:ℝ) ≤ (k:ℝ)+h by simp) u) m
  linarith only [m,mul_le_mul_of_nonneg_right t u,
    mul_le_mul_of_nonneg_left g (sub_nonneg.mpr e)]

end Xinghan.InfiniteRows

