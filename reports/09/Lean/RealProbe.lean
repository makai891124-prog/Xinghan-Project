import HistoryLimit
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A real threshold instrument on an arbitrary additive chart. -/
open Fourth Sixth MeasureTheory Filter Topology
noncomputable section
namespace Eighth

private def threshold (g : Site → ℝ) (a : ℝ) (u : Site) : Bool :=
  decide (g u ≤ a)

private theorem threshold_eval (g : Site → ℝ) (x y : Site) :
    (fun a => cut (threshold g a) [x,y]) =
      (Set.Ico (min (g x) (g y)) (max (g x) (g y))).indicator (fun _ => (1:ℝ)) := by
  funext a
  by_cases hx : g x ≤ a <;> by_cases hy : g y ≤ a <;>
    simp [Set.indicator, Set.mem_Ico, min_le_iff, cut, threshold,
      hx, hy, ← not_le]

private theorem threshold_int (g : Site → ℝ) (x y : Site) :
    Integrable (fun a => cut (threshold g a) [x,y]) volume := by
  rw [threshold_eval,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem threshold_bill (g : Site → ℝ) (x y : Site) :
    charge volume (threshold g) [x,y] = |g x - g y| := by
  unfold charge
  rw [threshold_eval,integral_indicator_const (1:ℝ) measurableSet_Ico,Real.volume_real_Ico,
      smul_eq_mul, mul_one, max_eq_left (sub_nonneg.mpr (min_le_max))]
  rcases le_total (g x) (g y) with h|h
  · rw [min_eq_left h,max_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]

private theorem left_chart : MeasurableEmbedding (Sum.inl : ℝ → ℝ ⊕ ℝ) := by
  refine ⟨Sum.inl_injective,measurable_inl,?_⟩
  intro s hs
  rw [measurableSet_sum_iff]
  have he : Sum.inr ⁻¹' ((Sum.inl : ℝ → ℝ ⊕ ℝ) '' s) = ∅ := by ext; simp
  rw [he,Set.preimage_image_eq _ Sum.inl_injective]
  exact ⟨hs,MeasurableSet.empty⟩

private theorem right_chart : MeasurableEmbedding (Sum.inr : ℝ → ℝ ⊕ ℝ) := by
  refine ⟨Sum.inr_injective,measurable_inr,?_⟩
  intro s hs
  rw [measurableSet_sum_iff]
  have he : Sum.inl ⁻¹' ((Sum.inr : ℝ → ℝ ⊕ ℝ) '' s) = ∅ := by ext; simp
  rw [he,Set.preimage_image_eq _ Sum.inr_injective]
  exact ⟨MeasurableSet.empty,hs⟩

/-- One binary instrument for the real chart, using Lebesgue thresholds for the real
component and twice the imaginary component. -/
theorem real_probe (f : Site →+ ℂ) (v : Site) (hv : f v ≠ 0) :
    ∃ (Ω : Type) (_inst : MeasurableSpace Ω) (μ : Measure Ω) (q : Ω → Site → Bool),
      (∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) ∧
      (∀ x y, charge μ q [x,y] = charge μ q [x-y,0]) ∧
      (∃ u : Site, ∃ c : ℝ, 0 < c ∧
        Tendsto (fun k : ℕ => charge μ q [k • u,0] / k) atTop (𝓝 c)) ∧
      (∀ x, charge μ q [x,0] = probeExt (f x)) := by
  let l : Measure (ℝ ⊕ ℝ) := Measure.map Sum.inl volume
  let r : Measure (ℝ ⊕ ℝ) := Measure.map Sum.inr volume
  let g := fun x => (f x).re
  let h := fun x => 2 * (f x).im
  let q : ℝ ⊕ ℝ → Site → Bool := Sum.elim (threshold g) (threshold h)
  have il (x y : Site) : Integrable (fun ω => cut (q ω) [x,y]) l :=
    left_chart.integrable_map_iff.mpr (threshold_int g x y)
  have ir (x y : Site) : Integrable (fun ω => cut (q ω) [x,y]) r :=
    right_chart.integrable_map_iff.mpr (threshold_int h x y)
  have bill (x y : Site) : charge (l+r) q [x,y] = probeExt (f x - f y) := by
    rw [charge,integral_add_measure (il x y) (ir x y)]
    dsimp only [l,r]
    rw [left_chart.integral_map,right_chart.integral_map]
    change charge volume (threshold g) [x,y] + charge volume (threshold h) [x,y] = _
    rw [threshold_bill,threshold_bill]
    simp [g,h,probeExt,← mul_sub,abs_mul]
  have bill0 (x : Site) : charge (l+r) q [x,0] = probeExt (f x) := by
    rw [bill,map_zero,sub_zero]
  refine ⟨ℝ ⊕ ℝ,inferInstance,l+r,q,fun x y => (il x y).add_measure (ir x y),?_,?_,bill0⟩
  · intro x y
    rw [bill0,bill,map_sub]
  · refine ⟨v,probeExt (f v),?_,?_⟩
    · have hv' : (f v).re ≠ 0 ∨ (f v).im ≠ 0 := by
        by_cases hx : (f v).re = 0
        · exact Or.inr (fun hy => hv (Complex.ext hx hy))
        · exact Or.inl hx
      unfold probeExt
      rcases hv' with hx|hy
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hx) (by positivity)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (by norm_num) (abs_pos.mpr hy))
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      rw [bill0,map_nsmul,nsmul_eq_mul,← Complex.ofReal_natCast,
        probeExt_scale _ (by positivity),mul_div_cancel_left₀ _ (by positivity)]

end Eighth
