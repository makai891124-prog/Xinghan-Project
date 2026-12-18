import Mixing
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology

namespace Mixing

/-- Rotation-invariant probability measure on unit directions. -/
def circleProb : Measure Circle := haarMeasure ⊤
deriving IsHaarMeasure

instance : IsProbabilityMeasure circleProb := IsProbabilityMeasure.mk haarMeasure_self

private theorem avg_cont (u : Circle) (f : Circle → ℝ) (hf : Continuous f)
    (n : ℕ) : Continuous (avg u f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have h₁ := ih.comp (continuous_id.mul (continuous_const (y := u)))
    have h₂ := ih.comp (continuous_id.mul (continuous_const (y := u⁻¹)))
    exact (h₁.add h₂).div_const _

private theorem avg_integral (u : Circle) (f : Circle → ℝ) (hf : Continuous f)
    (n : ℕ) : (∫ z, avg u f n z ∂circleProb) = ∫ z, f z ∂circleProb := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc := avg_cont u f hf n
    have ha (w : Circle) : Integrable (fun z => avg u f n (w*z)) circleProb :=
      (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [avg, mul_comm _ u, mul_comm _ u⁻¹]
    rw [integral_div, integral_add (ha _) (ha _), integral_mul_left_eq_self,
      integral_mul_left_eq_self, ih]
    ring

/-- The uniform limit in the mixing theorem equals the normalized
rotation-invariant integral of the initial angular profile. -/
theorem haar_constant (u : Circle) (f : Circle → ℝ) (hf : Continuous f) {c : ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Circle, |avg u f n z - c| < ε) :
    (∫ z, f z ∂circleProb) = c := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ := |(∫ z, f z ∂circleProb) - c| / 2
  obtain ⟨N,hN⟩ := h δ (half_pos hp)
  have hi : Integrable (avg u f N) circleProb :=
    (avg_cont u f hf N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlo := integral_mono (integrable_const (c-δ)) hi
    (fun z => by linarith [(abs_lt.mp (hN N le_rfl z)).1])
  have hhi := integral_mono hi (integrable_const (c+δ))
    (fun z => by linarith [(abs_lt.mp (hN N le_rfl z)).2])
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, avg_integral u f hf N] at hlo hhi
  apply (half_lt_self hp).not_ge
  change _ ≤ δ
  rw [abs_le]
  constructor <;> linarith

/-- Both averaging schemes converge to the same normalized integral. -/
theorem mix_haar (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    (f : Circle → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hp : ∃ z, 0 < f z) :
    0 < (∫ z, f z ∂circleProb) ∧ ∀ w : ℕ → Circle,
      Tendsto (fun n => avg u f n (w n)) atTop (𝓝 (∫ z, f z ∂circleProb)) ∧
      Tendsto (fun n => distinctAvg u f n (w n)) atTop (𝓝 (∫ z, f z ∂circleProb)) := by
  obtain ⟨c,hc,h⟩ := mix_uniform u hu f hf hn hp
  rw [haar_constant u f hf h]
  have hd := distinct_limit u f hf hn h
  refine ⟨hc, fun w => ⟨Metric.tendsto_atTop.mpr ?_, Metric.tendsto_atTop.mpr ?_⟩⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := h ε hε
    exact ⟨N, fun n hn' => by rw [Real.dist_eq]; exact hN n hn' (w n)⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := hd ε hε
    exact ⟨N, fun n hn' => by rw [Real.dist_eq]; exact hN n hn' (w n)⟩

end Mixing
