import TypicalOpt

/-! Positive failure tolerance, for both timings and general uncertainty v.
The parameter n counts transitions. The root index is the word length n+1. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

variable {n : ℕ} {P Q v p δ ε : ℝ}

def sensitivity (P Q v : ℝ) := slope P Q + Real.log v + 1

theorem slope_nn (hQ : 0 < Q) (hP : Q ≤ P) : 0 ≤ slope P Q :=
  div_nonneg (sub_nonneg.mpr (Real.log_le_log hQ hP)) (by norm_num)

theorem sensitivity_pos (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v) :
    0 < sensitivity P Q v := by
  rw [sensitivity]
  have := slope_nn hQ hP
  have := Real.log_nonneg hv
  positivity

theorem log_upper (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hε : 0 < ε) (hs : (band ε n).Nonempty) :
    Real.log (cap P Q v (band ε n)) ≤
      (center P Q + sensitivity P Q v * ε)*((n:ℝ)+1) := by
  let s := band ε n
  obtain ⟨a,ha,ea⟩ := lo_mem hs
  obtain ⟨b,hb,eb⟩ := hi_mem hs
  have al := (abs_le.mp (Finset.mem_filter.mp ha).2).1
  have bh := (abs_le.mp (Finset.mem_filter.mp hb).2).2
  change -(ε*((n:ℝ)+1)) ≤ 2*(count a:ℝ)-((n:ℝ)+1) at al
  change 2*(count b:ℝ)-((n:ℝ)+1) ≤ ε*((n:ℝ)+1) at bh
  rw [ea] at al
  rw [eb] at bh
  have w : (hi s : ℝ) - (lo s : ℝ) ≤ ε*((n:ℝ)+1) := by
    unfold s; linarith
  rw [log_cap hQ hP hv hs,sensitivity]
  have t := mul_le_mul_of_nonneg_left bh (slope_nn hQ hP)
  have u := mul_le_mul_of_nonneg_left w (Real.log_nonneg hv)
  unfold s at u
  linarith [show 0 < ε*((n:ℝ)+1) by positivity]

theorem log_lower (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v) (hε : 0 < ε)
    {s : Finset (Word n)} {a : Word n} (ha : a ∈ s) (hb : a ∈ band ε n) :
    (center P Q - sensitivity P Q v * ε)*((n:ℝ)+1) ≤ Real.log (cap P Q v s) := by
  have hs : s.Nonempty := ⟨_,ha⟩
  have al := (abs_le.mp (Finset.mem_filter.mp hb).2).1
  change -(ε*((n:ℝ)+1)) ≤ 2*(count a:ℝ)-((n:ℝ)+1) at al
  have d : (count a : ℝ) ≤ hi s := by exact_mod_cast hi_ge ha
  have f : -(ε*((n:ℝ)+1)) ≤ 2*(hi s:ℝ)-((n:ℝ)+1) := by linarith
  have w : (lo s : ℝ) ≤ hi s := by exact_mod_cast (endpoints hs).1
  have t := mul_le_mul_of_nonneg_left f (slope_nn hQ hP)
  have u := mul_nonneg (Real.log_nonneg hv) (sub_nonneg.mpr w)
  have y : 0 < ε*((n:ℝ)+1) := by positivity
  rw [log_cap hQ hP hv hs,sensitivity]
  linarith [mul_nonneg (Real.log_nonneg hv) y.le]

theorem log_limit (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => Real.log (optimum P Q v p δ n) / ((n:ℝ)+1)) atTop
      (𝓝 (center P Q)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := (η/2) / sensitivity P Q v
  have h := sensitivity_pos hQ hP hv
  have he : 0 < ε := div_pos (by positivity) h
  have eq : sensitivity P Q v * ε = η/2 := mul_div_cancel₀ _ h.ne'
  filter_upwards [typical_window hp hP' he hd hD] with n hn
  obtain ⟨hs,least⟩ := optimum_spec P Q v p hd.le n
  obtain ⟨a,ha,hb⟩ := hn.2 _ hs
  have above := (Real.log_le_log (cap_pos hQ hP hv _) (least _ hn.1)).trans
    (log_upper hQ hP hv he (retained_ne hD hn.1))
  have below := log_lower hQ hP hv he ha hb
  rw [eq] at above below
  have m : 0 < (n:ℝ)+1 := by positivity
  have u := (div_le_iff₀ m).mpr above
  have l := (le_div_iff₀ m).mpr below
  rw [Real.dist_eq,abs_lt]
  unfold optimum at *
  constructor <;> linarith

theorem root_limit (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => optimum P Q v p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.sqrt (P*Q))) := by
  have e : Real.exp (center P Q) = Real.sqrt (P*Q) := by
    rw [center,Real.exp_half,Real.exp_add,Real.exp_log (hQ.trans_le hP),Real.exp_log hQ]
  rw [← e]
  apply (log_limit hQ hP hv hp hP' hd hD).rexp.congr'
  filter_upwards with n
  have h : 0 < optimum P Q v p δ n := cap_pos hQ hP hv _
  rw [Real.rpow_def_of_pos h,mul_one_div]

theorem both_timings {g : ℝ} (hg : 0 < g) (hgQ : g ≤ Q) (hP : Q ≤ P)
    (hp : 0 < p) (hP' : p < 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => optimum P Q (Q/g) p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.sqrt (P*Q))) ∧
    Tendsto (fun n : ℕ => optimum P Q 1 p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.sqrt (P*Q))) :=
  ⟨root_limit (hg.trans_le hgQ) hP ((one_le_div hg).mpr hgQ) hp hP' hd hD,
   root_limit (hg.trans_le hgQ) hP le_rfl hp hP' hd hD⟩

end Ninth.Typical
