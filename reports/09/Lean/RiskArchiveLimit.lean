import RiskArchive
import TypicalWindow

/-! Positive failure tolerance for archives. Cost is additive over retained
raw paths. A single typical path is not a lower bound of the right order,
so we retain a fixed positive mass inside each narrow window. -/
open Fourth Sixth.Response Seventh.Path Seventh.Turn Eighth.Reserve
open Ninth.Typical hiding count plus
open Filter Topology
noncomputable section
namespace Ninth.Risk

variable {U V : Op} {p δ ε η : ℝ} {n : ℕ}

private theorem band_bill (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 < p) (hP : p < 1) (hd : |contrast (count U) (count V) (err p)| * ε ≤ η)
    (s : Finset (Word (n+1))) (hs : s ⊆ window p ε n) :
    let c := centerRate (count U) (count V) (err p)
    mass p s * (2*Real.exp ((c-η)*((n:ℝ)+1))) ≤ archiveFee U V p s ∧
    archiveFee U V p s ≤ mass p s * (2*Real.exp ((c+η)*((n:ℝ)+1))) := by
  let d := contrast (count U) (count V) (err p)
  have h (a : Word (n+1)) (ha : a ∈ s) :
      |d * Typical.residual p (n+1) a.1 a.2| ≤ η*((n:ℝ)+1) := by
    rw [abs_mul]
    calc
      _ ≤ |d| * (ε*((n:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp (hs ha)).2 (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hd (by positivity)
  dsimp only
  simp only [mass,Finset.sum_mul,archiveFee]
  constructor <;> refine Finset.sum_le_sum ?_ <;> intro a ha <;>
    rw [path_identity hu hv hp hP,Nat.cast_add,Nat.cast_one] <;>
    apply mul_le_mul_of_nonneg_left _ (path_pos hp hP a).le <;>
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2) <;>
    apply Real.exp_le_exp.mpr
  · have he := (abs_le.mp (h a ha)).1
    dsimp only [d] at he
    linarith
  · have he := (abs_le.mp (h a ha)).2
    dsimp only [d] at he
    linarith

theorem archive_bounds (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 < p) (hP : p < 1) (hd : 0 < δ) (hD : δ < 1) (hη : 0 < η) :
    let c := centerRate (count U) (count V) (err p)
    ∀ᶠ n : ℕ in atTop, (1-δ)*Real.exp ((c-η)*((n:ℝ)+1)) ≤ archiveOpt U V p δ n ∧
      archiveOpt U V p δ n ≤ 2*Real.exp ((c+η)*((n:ℝ)+1)) := by
  let d := contrast (count U) (count V) (err p)
  let ε := η/(|d|+1)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : |d| * ε ≤ η := by
    have h : (|d|+1)*ε=η := mul_div_cancel₀ _ (by positivity)
    linarith
  have hδ : 0 < (1-δ)/2 := by linarith
  filter_upwards [response_window hp.le hP.le hε hd hD,
    outside_response hp.le hP.le hε hδ] with n h₁ h₂
  let s := retained U V p δ n
  let z := s ∩ window p ε n
  have hz : z ⊆ s := Finset.inter_subset_left
  have hz' : z ⊆ window p ε n := Finset.inter_subset_right
  obtain ⟨hm,hl⟩ := archive_spec U V p hd.le n
  have hout : mass p (s \ z) < (1-δ)/2 := by
    refine h₂ _ ?_
    intro a ha ha'
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1,ha'⟩)
  have hw : mass p (s \ z) + mass p z = mass p s := Finset.sum_sdiff hz
  have hlow : (1-δ)/2 ≤ mass p z := by change 1-δ ≤ mass p s at hm;linarith
  have hupp : mass p (window p ε n) ≤ 1 := by
    rw [← total_mass p (n+1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => (path_pos hp hP a).le)
  let c := centerRate (count U) (count V) (err p)
  constructor
  · refine le_trans ?_ (le_trans (band_bill hu hv hp hP hs z hz').1 ?_)
    · rw [show (1-δ)*Real.exp ((c-η)*((n:ℝ)+1)) =
          (1-δ)/2 * (2*Real.exp ((c-η)*((n:ℝ)+1))) by ring]
      exact mul_le_mul_of_nonneg_right hlow (by positivity)
    · exact Finset.sum_le_sum_of_subset_of_nonneg hz
        (fun a _ _ => (charge_pos hu hv p a).le)
  · exact (hl _ h₁.1).trans ((band_bill hu hv hp hP hs _ (Finset.Subset.refl _)).2.trans
        (mul_le_of_le_one_left (by positivity) hupp))

theorem archive_log_limit (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 < p) (hP : p < 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => Real.log (archiveOpt U V p δ n)/((n:ℝ)+1)) atTop
      (𝓝 (centerRate (count U) (count V) (err p))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have he : 0 < η/2 := by positivity
  have ht := sub_pos.mpr hD
  filter_upwards [archive_bounds hu hv hp hP hd hD he,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((-Real.log (1-δ))/(η/2))),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (Real.log 2/(η/2)))] with n hn h₁ h₂
  have h0 : 0 < ((n:ℝ)+1) := by positivity
  have hc : 0 < archiveOpt U V p δ n := lt_of_lt_of_le (by positivity) hn.1
  have hc₁ := Real.log_le_log (by positivity) hn.1
  have hc₂ := Real.log_le_log hc hn.2
  rw [Real.log_mul ht.ne' (by positivity),Real.log_exp] at hc₁
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hc₂
  have h₁' := (div_lt_iff₀ he).mp h₁
  have h₂' := (div_lt_iff₀ he).mp h₂
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ h0]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ h0]
    linarith

/-- The exponent counts n+1 prediction/compensation steps. The archive
also retains the raw initial sign, so raw inputs have length n+2. -/
theorem archive_limit (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 < p) (hP : p < 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => archiveOpt U V p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (Real.exp (entropy (err p)) * (count U:ℝ)^(err p) * (count V:ℝ)^(1-err p))) := by
  have hU : 0 < (count U : ℝ) := by exact_mod_cast hu
  have hV : 0 < (count V : ℝ) := by exact_mod_cast hv
  have e : Real.exp (centerRate (count U) (count V) (err p)) =
      Real.exp (entropy (err p)) * (count U:ℝ)^(err p) * (count V:ℝ)^(1-err p) := by
    rw [centerRate,Real.exp_add,Real.exp_add,Real.rpow_def_of_pos hU,
      Real.rpow_def_of_pos hV,mul_comm (err p) (Real.log _),mul_comm (1-err p) (Real.log _)]
  rw [← e]
  apply (archive_log_limit hu hv hp hP hd hD).rexp.congr'
  filter_upwards with n
  have hc : 0 < archiveOpt U V p δ n :=
    Finset.sum_pos (fun w _ => charge_pos hu hv p w)
      (retained_ne hD (archive_spec U V p hd.le n).1)
  rw [Real.rpow_def_of_pos hc,mul_one_div]

end Ninth.Risk

