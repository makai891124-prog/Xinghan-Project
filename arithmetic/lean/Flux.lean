import Mathlib

namespace Xinghan.Flux
open Finset
noncomputable section

def deficit (x : ℝ) := max (1-x) 0
def excess (x : ℝ) := max (x-1) 0

theorem balance (x : ℝ) : deficit x = 1-x+excess x := by
  unfold deficit excess
  rcases le_total x 1 with h|h
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

theorem deficit_nonneg (x : ℝ) : 0 ≤ deficit x := le_max_right _ _

theorem complement (x : ℝ) : 1 ≤ x + deficit x := by
  have h : 1-x ≤ deficit x := le_max_left _ _
  linarith

variable {ι : Type*}

/-- A subset of the outgoing mass is enough. No matched weights on discarded
edges are required. T is the full set of extensions and U is one band. -/
theorem lower_to_upper (T U : Finset ι) (w y : ι → ℝ) (x e δ : ℝ)
    (hu : U ⊆ T) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hm : ∑ i ∈ T, w i ≤ 1 + δ)
    (h : 1 - e ≤ x + ∑ i ∈ T, w i * y i) :
    (∑ i ∈ U, w i * deficit (y i)) ≤
      x + e + δ + ∑ i ∈ T, w i * excess (y i) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hu (f := fun i => w i * deficit (y i))
    fun i hi _ => mul_nonneg (hw i hi) (deficit_nonneg _)) ?_
  simp_rw [balance, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib]
  linarith

theorem upper_to_lower (T U : Finset ι) (w y : ι → ℝ) (x e : ℝ)
    (hu : U ⊆ T) (hw : ∀ i ∈ T, 0 ≤ w i) (hy : ∀ i ∈ T, 0 ≤ y i)
    (h : x + ∑ i ∈ T, w i * y i ≤ 1 + e) :
    (∑ i ∈ U, w i * y i) ≤ deficit x + e := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hu (f := fun i => w i * y i)
    fun i hi _ => mul_nonneg (hw i hi) (hy i hi)) ?_
  linarith [complement x]

/-- Integrated defect transfer. The hypothesis compares conditional sampling
of the marked band to the unrestricted prime-splitting measure. -/
theorem average {κ : Type*} (D : Finset ι) (Q : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (w z : ι → κ → ℝ) (bad : ι → ℝ) (K : ℝ)
    (ha : ∀ d ∈ D, 0 ≤ a d) (hK : 0 ≤ K)
    (hz : ∀ d ∈ D, ∀ q ∈ Q, 0 ≤ z d q)
    (hb : ∀ d ∈ D, ∀ q ∈ Q, b q ≤ K*w d q)
    (h : ∀ d ∈ D, ∑ q ∈ Q, w d q * z d q ≤ bad d) :
    (∑ d ∈ D, a d * ∑ q ∈ Q, b q * z d q) ≤ K * ∑ d ∈ D, a d * bad d := by
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [mul_left_comm K]
  apply mul_le_mul_of_nonneg_left _ (ha d hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h d hd) hK)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb d hd q hq) (hz d hd q hq)

/-- x,y are marked first. Appending z and then w gives a low four-factor
frequency. Starting at x,z,w and appending y predicts the reverse. -/
theorem bridge {K a b c d f g e₁ e₂ e₃ : ℝ}
    (hk : 0 ≤ K)
    (h₁ : b ≤ K*(a+e₁)) (h₂ : c ≤ K*(b+e₂))
    (h₃ : d ≤ K*(f+e₃)) (h₄ : g ≤ c+d) :
    g ≤ K*(K*(a+e₁)+e₂)+K*(f+e₃) := by
  exact h₄.trans (add_le_add
    (h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) hk)) h₃)

end
end Xinghan.Flux
