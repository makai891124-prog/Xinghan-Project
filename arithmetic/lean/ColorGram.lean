import Mathlib

namespace Xinghan.ColorGram
open Finset

variable {ι κ : Type*}

theorem other_colors (D : Finset κ) [DecidableEq κ]
    (w : κ → ℝ) (d : κ) (hd : d ∈ D) (hw : ∀ q ∈ D, 0 ≤ w q)
    (hm : ∀ q ∈ D, w q ≤ w d) :
    ((∑ q ∈ D, w q) - w d)^2 ≤
    ∑ q ∈ D, ∑ r ∈ D, if r = q then 0 else w q * w r := by
  have hde : w d ≤ ∑ q ∈ D, w q := single_le_sum hw hd
  have h : (∑ q ∈ D, w q) * ((∑ q ∈ D, w q) - w d) ≤
      ∑ q ∈ D, ∑ r ∈ D, if r = q then 0 else w q * w r := by
    rw [sum_mul]
    refine sum_le_sum fun q hq => ?_
    have eq : (∑ r ∈ D, if r = q then (0:ℝ) else w q * w r) =
        w q * ((∑ r ∈ D, w r) - w q) := by
      rw [← sum_erase_add _ _ hq, ← sum_erase_add _ w hq]
      rw [ite_eq_left rfl, add_zero, add_sub_cancel_right, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      exact ite_eq_right (mem_erase.mp hr).1
    rw [eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hm q hq) _) (hw q hq)
  rw [sq]
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (hw d hd)) (sub_nonneg.mpr hde)) h

theorem mixed_paths (I : Finset ι) (m b : ι → ℝ) (K ρ : ℝ)
    (hm : ∀ i ∈ I, 0 ≤ m i)
    (h : ∑ i ∈ I, m i * (b i)^2 ≤ K * ρ * (∑ i ∈ I, m i)^2) :
    (∑ i ∈ I, m i * b i)^2 ≤ K * ρ * (∑ i ∈ I, m i)^3 := by
  have c := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (m i))
      (fun i => Real.sqrt (m i) * b i)
  have a : ∀ i ∈ I, Real.sqrt (m i) * (Real.sqrt (m i) * b i) = m i * b i := by
    intro i hi
    rw [← mul_assoc, ← sq, Real.sq_sqrt (hm i hi)]
  have e : ∀ i ∈ I, (Real.sqrt (m i) * b i)^2 = m i * (b i)^2 := by
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hm i hi)]
  rw [sum_congr rfl a, sum_congr rfl (fun i hi => Real.sq_sqrt (hm i hi)),
    sum_congr rfl e] at c
  exact c.trans ((mul_le_mul_of_nonneg_left h (sum_nonneg hm)).trans_eq (by ring))

theorem incident_mass (I : Finset ι) [DecidableEq κ] (m : ι → ℝ)
    (E : ι → ι → ℝ) (c : ι → κ) (d : κ)
    (hm : ∀ i ∈ I, 0 ≤ m i)
    (he : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ E i j ∧ E i j ≤ 1)
    (hs : ∀ i ∈ I, ∀ j ∈ I, E i j = E j i) :
    (∑ i ∈ I, ∑ j ∈ I, m i * m j * E i j) ≤
    (∑ i ∈ I, if c i = d then m i else 0)^2 +
    2 * ∑ i ∈ I, ∑ j ∈ I, if c i = d then 0 else m i * m j * E i j := by
  let b := fun i j => if c i = d then 0 else m i * m j * E i j
  have t : (∑ i ∈ I, ∑ j ∈ I, b i j) = ∑ i ∈ I, ∑ j ∈ I, b j i := by rw [sum_comm]
  change _ ≤ _ + 2 * ∑ i ∈ I, ∑ j ∈ I, b i j
  rw [two_mul]
  conv_rhs => rhs; rhs; rw [t]
  simp only [sq, mul_sum, sum_mul, ← sum_add_distrib, b]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [← hs i hi j hj, mul_comm (m j) (m i)]
  have pos : 0 ≤ m i * m j * E i j :=
    mul_nonneg (mul_nonneg (hm i hi) (hm j hj)) (he i hi j hj).1
  have bound := mul_le_mul_of_nonneg_left (he i hi j hj).2
      (mul_nonneg (hm i hi) (hm j hj))
  by_cases h : c i = d <;> by_cases k : c j = d <;> simp [h,k] <;> linarith

theorem sum_square_roots (D : Finset κ) (e u b : κ → ℝ)
    (hu : ∀ d ∈ D, 0 ≤ u d) (hb : ∀ d ∈ D, 0 ≤ b d)
    (he : ∀ d ∈ D, e d ≤ (u d)^2 + 2 * b d) :
    (∑ d ∈ D, Real.sqrt (e d)) ≤
      (∑ d ∈ D, u d) + Real.sqrt (D.card * (2 * ∑ d ∈ D, b d)) := by
  have h (d : κ) (hd : d ∈ D) :
      Real.sqrt (e d) ≤ u d + Real.sqrt (2 * b d) := by
    have t := mul_nonneg (hu d hd) (Real.sqrt_nonneg (2 * b d))
    refine (Real.sqrt_le_iff.mpr ⟨add_nonneg (hu d hd) (Real.sqrt_nonneg _),?_⟩)
    rw [add_sq, Real.sq_sqrt (mul_nonneg (by norm_num) (hb d hd))]
    linarith only [he d hd, t]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib]
  apply add_le_add_right
  have a := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ))
      (fun d => Real.sqrt (2 * b d))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at a
  rw [sum_congr rfl (fun d hd => Real.sq_sqrt
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb d hd))), ← mul_sum] at a
  exact Real.le_sqrt_of_sq_le a

end Xinghan.ColorGram
#print axioms Xinghan.ColorGram.other_colors
#print axioms Xinghan.ColorGram.mixed_paths
#print axioms Xinghan.ColorGram.incident_mass
#print axioms Xinghan.ColorGram.sum_square_roots
