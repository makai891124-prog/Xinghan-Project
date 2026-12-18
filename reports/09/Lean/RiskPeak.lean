import RiskGrowth

/-! Section 24. For fixed finite horizon, as t tends to infinity, the
power mean sees the worst positive-probability endpoint, even if a
larger endpoint is combinatorially possible but has probability zero. -/

open Filter Topology Seventh.Path Seventh.Turn Fourth Sixth.Response
open Eighth.Reserve
noncomputable section
namespace Ninth.Risk

private theorem finite_peak {W : Type} [Fintype W] {w c : W → ℝ} {m : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i) (he : ∑ i, w i = 1)
    (hm : IsGreatest {v | ∃ i, 0 < w i ∧ c i = v} m) :
    Tendsto (fun t : ℝ => (∑ i, w i * (c i)^t)^(1/t)) atTop (𝓝 m) := by
  obtain ⟨⟨j,hj,rfl⟩,hu⟩ := hm
  have hr : Tendsto (fun t : ℝ => (w j)^(1/t)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := w j)).rpow
      (tendsto_inv_atTop_zero (𝕜 := ℝ)) (.inl hj.ne')
    simpa only [one_div,Real.rpow_zero] using h
  have hl := hr.mul_const (c j)
  rw [one_mul] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h : w j * c j ^ t ≤ ∑ i, w i * c i ^ t :=
      Finset.single_le_sum (f := fun i => w i * c i ^ t)
        (fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hc i) t)) (Finset.mem_univ j)
    have hh := Real.rpow_le_rpow (mul_nonneg hj.le (Real.rpow_nonneg (hc j) t))
        h (one_div_pos.mpr ht).le
    rw [Real.mul_rpow hj.le (Real.rpow_nonneg (hc j) t),one_div,Real.rpow_rpow_inv
      (hc j) ht.ne'] at hh
    simpa only [one_div] using hh
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h : ∑ i, w i * c i ^ t ≤ c j ^ t := by
      calc
        _ ≤ ∑ i, w i * c j ^ t := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (hw i).eq_or_lt with h | h
          · rw [← h,zero_mul,zero_mul]
          · exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hc i) (hu ⟨i,h,rfl⟩) ht.le) h.le
        _ = _ := by rw [← Finset.sum_mul,he,one_mul]
    have hh := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hc i) t))
        h (one_div_pos.mpr ht).le
    rw [one_div,Real.rpow_rpow_inv (hc j) ht.ne'] at hh
    simpa only [one_div] using hh

theorem moment_peak {U V : Op} {p m : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (n : ℕ)
    (hm : IsGreatest (loads (count U) (count V) p p n) m) :
    Tendsto (fun t : ℝ => (moment U V p t n)^(1/t)) atTop (𝓝 m) := by
  rw [loads_eq_count] at hm
  apply finite_peak (W := Word n) (w := fullWeight p p n)
    (c := fun i => (count (compose U V n i.1 i.2) : ℝ)) _ _ _ hm
  · exact fun i => mul_nonneg (by norm_num) (weight_nn p p hp hP hp hP n i.1 i.2)
  · exact fun _ => Nat.cast_nonneg _
  · have h := full_mass p p n
    rwa [(enumerator n).sum_comp (fullWeight p p n)] at h

theorem positive_limit {U V : Op} {p : ℝ} (hp : 0 < p) (hP : p ≤ 1)
    (hv : 0 < count V) (hvu : count V ≤ count U) (n : ℕ) :
    Tendsto (fun t : ℝ => (moment U V p t n)^(1/t)) atTop (𝓝 ((count U : ℝ)^(n+1))) :=
  moment_peak hp.le hP n (positive_peak (by exact_mod_cast hv) (by exact_mod_cast hvu) hp p n)

end Ninth.Risk

