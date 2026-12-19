import Mathlib
namespace Xinghan.ReuseMetric
open Finset
variable {ι κ : Type*}

noncomputable def sq (S : Finset ι) (m f : ι → ℝ) :=
  ∑ i ∈ S, m i * (f i)^2

theorem invisible (S : Finset ι) (m f : ι → ℝ) (hm : ∀ i ∈ S, 0 < m i) :
    sq S m f = 0 ↔ ∀ i ∈ S, f i = 0 := by
  unfold sq
  rw [sum_eq_zero_iff_of_nonneg (fun i h => mul_nonneg (hm i h).le (sq_nonneg _))]
  constructor
  · intro h i hi
    by_contra hf
    exact (mul_ne_zero (hm i hi).ne' (pow_ne_zero 2 hf)) (h i hi)
  · intro h i hi
    simp [h i hi]

theorem compare (S : Finset ι) (m n f : ι → ℝ) (c : ℝ) (h : ∀ i ∈ S, m i ≤ c * n i) :
    sq S m f ≤ c * sq S n f := by
  unfold sq
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem repeat_bound (S : Finset ι) (m f : ι → ℝ) (r : ι → ℕ) {k : ℕ} {z : ℝ}
    (hr : ∀ i ∈ S, r i ≤ k) (hm : ∀ i ∈ S, 0 ≤ m i) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    z^k * sq S m f ≤ sq S (fun i => z^r i * m i) f ∧
      sq S (fun i => z^r i * m i) f ≤ sq S m f := by
  constructor
  · unfold sq
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one h0 h1 (hr i hi)) (hm i hi)) (sq_nonneg _)
  · rw [← one_mul (sq S m f)]
    exact compare _ _ _ _ _ (fun i hi =>
      mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1) (hm i hi))

theorem independent (S : Finset ι) (T : Finset κ) (m f : ι → ℝ) (n g : κ → ℝ) :
    sq (S ×ˢ T) (fun p => m p.1 * n p.2) (fun p => f p.1 * g p.2) =
      sq S m f * sq T n g := by
  unfold sq
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem log_serial (S : Finset ι) (T : Finset κ) (m f : ι → ℝ) (n g : κ → ℝ)
    (ha : sq S m f ≠ 0) (hb : sq T n g ≠ 0) :
    Real.log (sq (S ×ˢ T) (fun p => m p.1 * n p.2) (fun p => f p.1 * g p.2)) =
      Real.log (sq S m f) + Real.log (sq T n g) := by
  rw [independent, Real.log_mul ha hb]

theorem same_row (S : Finset ι) (m f : ι → ℝ) (hp : ∑ i ∈ S, m i = 1) :
    sq S m (fun i => f i * f i) - sq S m f ^ 2 =
        sq S m (fun i => f i ^ 2 - sq S m f) := by
  let a := sq S m f
  have hh : sq S m (fun i => f i ^ 2 - a) =
      sq S m (fun i => f i * f i) - (2*a) * sq S m f + a^2 * ∑ i ∈ S, m i := by
    unfold sq
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  change _ = sq S m (fun i => f i ^ 2 - a)
  rw [hh,hp]
  dsimp [a]
  ring

theorem exact_diagonal (S : Finset ι) (m f : ι → ℝ) (hp : ∑ i ∈ S, m i = 1)
    (hm : ∀ i ∈ S, 0 < m i) :
    sq S m (fun i => f i * f i) = sq S m f ^ 2 ↔
        ∀ i ∈ S, f i ^ 2 = sq S m f := by
  rw [← sub_eq_zero, same_row _ _ _ hp, invisible _ _ _ hm]
  simp only [sub_eq_zero]
end Xinghan.ReuseMetric
