import TypicalWindow

/-! With causal switching, optimize over retained sets of *raw* histories before
mapping them to error words. The limiting rate uses the error bias, not 1/2. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

variable {n : ℕ} {P Q v p δ ε : ℝ}

def biased (P Q p : ℝ) := Real.log P * err p + Real.log Q * (1-err p)

theorem biased_cost (p : ℝ) (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    {s : Finset (Word n)} (hs : s.Nonempty) :
    Real.log (cap P Q v s) = biased P Q p * ((n:ℝ)+1)
      + 2 * slope P Q * ((hi s:ℝ)-err p * ((n:ℝ)+1))
      + Real.log v * ((hi s:ℝ)-(lo s:ℝ)) := by
  rw [log_cap hQ hP hv hs,center,slope,biased]; ring

theorem upper_response (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hε : 0 < ε) (hs : (window p ε n).Nonempty) :
    Real.log (bill P Q v p (window p ε n)) ≤
      (biased P Q p + 2*sensitivity P Q v * ε)*((n:ℝ)+1) := by
  let s := (window p ε n).image (errors p)
  have hn : s.Nonempty := hs.image (errors p)
  obtain ⟨a,ha,ea⟩ := lo_mem hn
  obtain ⟨b,hb,eb⟩ := hi_mem hn
  have al := (abs_le.mp (window_errors ha)).1
  have bh := (abs_le.mp (window_errors hb)).2
  rw [ea] at al
  rw [eb] at bh
  have w : (hi s : ℝ) - (lo s : ℝ) ≤ 2*ε*((n:ℝ)+1) := by linarith
  rw [bill,biased_cost p hQ hP hv hn,sensitivity]
  have t := mul_le_mul_of_nonneg_left bh (slope_nn hQ hP)
  have u := mul_le_mul_of_nonneg_left w (Real.log_nonneg hv)
  linarith [show 0 < ε*((n:ℝ)+1) by positivity]

theorem lower_response (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v) (hε : 0 < ε)
    {s : Finset (Word (n+1))} {a : Word (n+1)} (ha : a ∈ s) (hb : a ∈ window p ε n) :
    (biased P Q p - 2*sensitivity P Q v * ε)*((n:ℝ)+1) ≤ Real.log (bill P Q v p s) := by
  let t := s.image (errors p)
  have ht : errors p a ∈ t := Finset.mem_image_of_mem _ ha
  have hs : t.Nonempty := ⟨_,ht⟩
  have al := (abs_le.mp (window_errors (Finset.mem_image_of_mem (errors p) hb))).1
  have d : (count (errors p a) : ℝ) ≤ hi t := by exact_mod_cast hi_ge ht
  have f : -(ε*((n:ℝ)+1)) ≤ (hi t:ℝ)-err p*((n:ℝ)+1) := by linarith
  have w : (lo t : ℝ) ≤ hi t := by exact_mod_cast (endpoints hs).1
  have i := mul_le_mul_of_nonneg_left f (slope_nn hQ hP)
  have u := mul_nonneg (Real.log_nonneg hv) (sub_nonneg.mpr w)
  have y : 0 < ε*((n:ℝ)+1) := by positivity
  rw [bill,biased_cost p hQ hP hv hs,sensitivity]
  linarith [mul_nonneg (Real.log_nonneg hv) y.le]

theorem log_response (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 ≤ p) (hP' : p ≤ 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => Real.log (minimum P Q v p δ n) / ((n:ℝ)+1)) atTop
      (𝓝 (biased P Q p)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := (η/2) / (2*sensitivity P Q v)
  have h := mul_pos (by norm_num : (0:ℝ)<2) (sensitivity_pos hQ hP hv)
  have he : 0 < ε := div_pos (by positivity) h
  have eq : 2*sensitivity P Q v * ε = η/2 := mul_div_cancel₀ _ h.ne'
  filter_upwards [response_window hp hP' he hd hD] with n hn
  obtain ⟨hs,least⟩ := minimum_spec P Q v p hd.le n
  obtain ⟨a,ha,hb⟩ := hn.2 _ hs
  have above := (Real.log_le_log (show 0 < minimum P Q v p δ n from cap_pos hQ hP hv _) (least _ hn.1)).trans
    (upper_response hQ hP hv he (retained_ne hD hn.1))
  have below := lower_response hQ hP hv he ha hb
  rw [eq] at above below
  have m : 0 < (n:ℝ)+1 := by positivity
  have u := (div_le_iff₀ m).mpr above
  have l := (le_div_iff₀ m).mpr below
  rw [Real.dist_eq,abs_lt]
  unfold minimum at *
  constructor <;> linarith

theorem response_limit (hQ : 0 < Q) (hP : Q ≤ P) (hv : 1 ≤ v)
    (hp : 0 ≤ p) (hP' : p ≤ 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => minimum P Q v p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (P^err p * Q^(1-err p))) := by
  have e : Real.exp (biased P Q p) = P^err p * Q^(1-err p) := by
    rw [biased,Real.exp_add,Real.rpow_def_of_pos (hQ.trans_le hP),Real.rpow_def_of_pos hQ]
  rw [← e]
  apply (log_response hQ hP hv hp hP' hd hD).rexp.congr'
  filter_upwards with n
  have h : 0 < minimum P Q v p δ n := cap_pos hQ hP hv _
  rw [Real.rpow_def_of_pos h,mul_one_div]

theorem response_both {g : ℝ} (hg : 0 < g) (hgQ : g ≤ Q) (hP : Q ≤ P)
    (hp : 0 ≤ p) (hP' : p ≤ 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => minimum P Q (Q/g) p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (P^err p * Q^(1-err p))) ∧
    Tendsto (fun n : ℕ => minimum P Q 1 p δ n ^ (1/((n:ℝ)+1))) atTop
      (𝓝 (P^err p * Q^(1-err p))) :=
  ⟨response_limit (hg.trans_le hgQ) hP ((one_le_div hg).mpr hgQ) hp hP' hd hD,
   response_limit (hg.trans_le hgQ) hP le_rfl hp hP' hd hD⟩

end Ninth.Typical
