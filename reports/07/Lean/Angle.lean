import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open scoped ComplexConjugate
open Complex
noncomputable section
namespace Fourth

def step (m : ℕ) : ℂ := (m : ℂ) + I

theorem step_sq (m : ℕ) : ‖step m‖ ^ 2 = (m : ℝ)^2 + 1 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [step, sq]

theorem step_large {m : ℕ} (hm : 2 ≤ m) : 1 < ‖step m‖ := by
  have h : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  nlinarith [step_sq m, norm_nonneg (step m)]

def unitDir (v : ℂ) (h : v ≠ 0) : Circle :=
  ⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

theorem polar (v : ℂ) (h : v ≠ 0) : (‖v‖ : ℂ) * (unitDir v h : ℂ) = v := by
  change (‖v‖ : ℂ) * (v / (‖v‖ : ℂ)) = v
  exact mul_div_cancel₀ _ (by simp [h])

theorem trace_formula {m : ℕ} (h : step m ≠ 0) :
    ((unitDir (step m) h ^ 2 : Circle) : ℂ) +
    (((unitDir (step m) h ^ 2)⁻¹ : Circle) : ℂ) =
      (((2*((m:ℝ)^2 - 1))/((m:ℝ)^2+1) : ℝ) : ℂ) := by
  rw [Circle.coe_inv_eq_conj, Circle.coe_pow]
  change (step m / (‖step m‖ : ℂ))^2 + conj ((step m / (‖step m‖ : ℂ))^2) = _
  rw [map_pow, map_div₀, Complex.conj_ofReal, div_pow, div_pow, ← add_div,
      ← Complex.ofReal_pow, step_sq]
  push_cast
  congr 1
  simp only [step, map_add, map_natCast, Complex.conj_I]
  linear_combination 2 * Complex.I_sq

theorem no_resonance {m : ℕ} (hm : 2 ≤ m) (h : step m ≠ 0) :
    ∀ k : ℕ, 0 < k → unitDir (step m) h ^ (2*k) ≠ 1 := by
  intro k hk he
  let w := unitDir (step m) h ^ 2
  have hw : w ^ k = 1 := by rw [← pow_mul]; exact he
  have aux (z : Circle) (hz : z ^ k = 1) : IsIntegral ℤ (z : ℂ) := by
    apply IsIntegral.of_pow hk
    rw [← Circle.coe_pow, hz, Circle.coe_one]
    exact isIntegral_one
  have hi := (aux w hw).add (aux w⁻¹ (by rw [inv_pow, hw, inv_one]))
  have ht : (w : ℂ) + (↑(w⁻¹) : ℂ) =
      (((2*((m:ℝ)^2 - 1))/((m:ℝ)^2+1) : ℝ) : ℂ) := trace_formula h
  rw [ht] at hi
  obtain ⟨a, ha⟩ := hi.mem_range_ratCast_iff.mp
    ⟨2*((m:ℚ)^2-1)/((m:ℚ)^2+1), by push_cast; rfl⟩
  have hr : (a:ℝ) = 2*((m:ℝ)^2-1)/((m:ℝ)^2+1) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]; exact ha
  have h2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hl : (1:ℝ) < (a:ℝ) := by
    rw [hr, lt_div_iff₀ (by positivity)]
    nlinarith
  have hu : (a:ℝ) < 2 := by
    rw [hr, div_lt_iff₀ (by positivity)]
    linarith
  have hl' : (1:ℤ) < a := by exact_mod_cast hl
  have hu' : a < (2:ℤ) := by exact_mod_cast hu
  omega

end Fourth
