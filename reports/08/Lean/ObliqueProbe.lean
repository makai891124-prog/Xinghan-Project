import Chart
import FreeMoment
import RealProbe

open Filter Topology Fourth
open Sixth (probe probeExt probeExt_lip probeExt_scale)
noncomputable section
namespace Eighth

def gateLinear (b : Batch) (z : ℂ) : ℝ :=
  ∑ i, b.q i * probeExt (z * (b.u i : ℂ))

theorem gate_lip (b : Batch) (x y : ℂ) :
    |gateLinear b x - gateLinear b y| ≤ 3*‖x-y‖ := by
  unfold gateLinear
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, b.q i * (3*‖x-y‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (b.q_nn i)]
      have hh := probeExt_lip (x*(b.u i:ℂ)) (y*(b.u i:ℂ))
      rw [← sub_mul, norm_mul, Circle.norm_coe, mul_one] at hh
      exact mul_le_mul_of_nonneg_left hh (b.q_nn i)
    _ = _ := by rw [← Finset.sum_mul,b.q_sum,one_mul]

theorem gate_scale (b : Batch) (r : ℝ) (hr : 0 ≤ r) (z : Circle) :
    gateLinear b ((r:ℂ)*z) = r * b.avg probe z := by
  unfold gateLinear Batch.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (r:ℂ),probeExt_scale r hr,mul_left_comm]
  rfl

theorem gate_linear_one (b : Batch) : gateLinear b 1 = b.avg probe 1 := by
  simpa using gate_scale b 1 zero_le_one 1

theorem gate_avg_bound (b : Batch) (z : Circle) : b.avg probe z ≤ 3 := by
  have hb (w : Circle) : probe w ≤ 3 := by
    unfold probe
    linarith [Complex.abs_re_le_norm (w:ℂ),Complex.abs_im_le_norm (w:ℂ),Circle.norm_coe w]
  unfold Batch.avg
  calc
    _ ≤ ∑ i, b.q i * 3 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hb _) (b.q_nn i)
    _ = _ := by rw [← Finset.sum_mul,b.q_sum,one_mul]


theorem chart_round (A : Chart) (y : ℂ) :
    ∃ x : Site, ‖put A x - y‖ ≤ ‖A.toContinuousLinearMap‖*2 := by
  refine ⟨readSite (A.symm y),?_⟩
  change ‖A (snap (A.symm y)) - y‖ ≤ _
  have h := A.toContinuousLinearMap.le_opNorm (snap (A.symm y) - A.symm y)
  change ‖A _‖ ≤ _ at h
  rw [map_sub,A.apply_symm_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left (snap_error _) (norm_nonneg _))

theorem gate_bill (b : Batch) (A : Chart) (hb : ∀ i, Keeps A (b.v i)) (x : Site)
    {d : List Site → ℝ} (hd : ∀ a, d [a,0] = probeExt (put A a)) :
    b.bill A d [x,0] = b.scale * gateLinear b (put A x) := by
  unfold Batch.bill gateLinear
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.map_cons,List.map_nil,move_zero,hd,moved A _ (hb i)]
  have he : probeExt (b.v i * put A x) = ‖b.v i‖ * probeExt (put A x * (b.u i:ℂ)) := by
    rw [← probeExt_scale _ (norm_nonneg _),mul_left_comm _ (put A x),Batch.u,polar,mul_comm (put A x)]
  rw [he,Batch.q]
  have hs := b.scale_pos.ne'
  field_simp

theorem uniform_site {A : Chart} {u : Site} {s : ℕ → Batch} (hu : u ≠ 0)
    (hs : Fits A s) (ha : AllBinary A u s) :
    ∃ a : ℕ → ℝ, (∀ n, a n ≤ 3) ∧ (∀ n, 0 ≤ a n) ∧
    ∀ x : Site, Tendsto (fun n => gateLinear (s n) (put A x) - a n*‖put A x‖)
       atTop (𝓝 0) := by
  obtain ⟨Ω,inst,μ,q,hi,ht,hg,hd⟩ := real_probe (put A) u (put_ne _ hu)
  have h := ha μ q hi ht hg
  let a (n : ℕ) := (s n).avg probe (unitDir (put A u) (put_ne A hu))
  have hu' := norm_pos_iff.mpr (put_ne A hu)
  have hb n : a n ≤ 3 := gate_avg_bound _ _
  have hn n : 0 ≤ a n := by
    unfold a Batch.avg
    refine Finset.sum_nonneg (fun i _ => mul_nonneg ((s n).q_nn i) ?_)
    unfold probe
    positivity
  refine ⟨a,hb,hn,fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hlim := h.2 [x,0]
  simp only [List.map_cons,List.map_nil,map_zero,Fifth.half_pair,dist_zero_right] at hlim
  filter_upwards [h.1,Metric.tendsto_nhds.mp hlim (ε/(3*‖put A u‖)) (by positivity)] with n hp hl
  have he : (s n).bill A (charge μ q) [u,0] = (s n).scale*(‖put A u‖*a n) := by
    rw [gate_bill _ A (hs n) u hd]
    have eq := gate_scale (s n) _ hu'.le (unitDir (put A u) (put_ne A hu))
    rw [polar] at eq
    rw [eq]
  rw [he] at hp hl
  have hpos := (pos_of_mul_pos_right hp (s n).scale_pos.le)
  rw [Real.dist_eq,gate_bill _ _ (hs n) _ hd,mul_div_mul_left _ _ (s n).scale_pos.ne'] at hl
  have hm := mul_lt_mul_of_pos_right hl hpos
  rw [← abs_of_pos hpos,← abs_mul,abs_of_pos hpos,sub_mul,div_mul_cancel₀ _ hpos.ne',
    mul_comm ‖put A u‖ (a n),mul_left_comm _ (a n),div_mul_cancel₀ _ hu'.ne'] at hm
  rw [Real.dist_eq,sub_zero]
  refine hm.trans_le ?_
  calc
    _ ≤ ε / (3 * ‖put A u‖) * (3 * ‖put A u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n) hu'.le) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

theorem chart_circle {A : Chart} {u : Site} {s : ℕ → Batch} (hu : u ≠ 0)
    (hs : Fits A s) (ha : AllBinary A u s) (z : Circle) :
    Tendsto (fun n => (s n).avg probe z - (s n).avg probe 1) atTop (𝓝 0) := by
  obtain ⟨a,hb,hn,hx⟩ := uniform_site hu hs ha
  have h (w : Circle) : Tendsto (fun n => (s n).avg probe w - a n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let K := ‖A.toContinuousLinearMap‖*2
    let r := (6*K+1)/ε
    have hk : 0 ≤ K := by unfold K; positivity
    have hr : 0 < r := by unfold r; positivity
    have hre : r*ε = 6*K+1 := div_mul_cancel₀ _ hε.ne'
    obtain ⟨x,he⟩ := chart_round A ((r:ℂ)*(w:ℂ))
    have he' : |‖put A x‖ - r| ≤ K := by
      simpa [norm_mul,abs_of_pos hr] using (abs_norm_sub_norm_le _ _).trans he
    filter_upwards [Metric.tendsto_nhds.mp (hx x) 1 one_pos] with n h
    rw [Real.dist_eq,sub_zero] at h
    have hh := (gate_lip (s n) _ _).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))
    rw [gate_scale _ _ hr.le] at hh
    have hd := mul_le_mul_of_nonneg_left he' (hn n)
    rw [← abs_of_nonneg (hn n),← abs_mul,abs_of_nonneg (hn n),mul_sub] at hd
    change |_ - _| ≤ 3 * K at hh
    rw [Real.dist_eq,sub_zero,← mul_lt_mul_iff_right₀ hr,hre,← abs_of_pos hr,← abs_mul,
      mul_sub,abs_lt]
    rw [abs_le] at hh hd
    rw [abs_lt] at h
    constructor <;> linarith [mul_le_mul_of_nonneg_right (hb n) hk]
  simpa only [sub_sub_sub_cancel_right,sub_zero] using (h z).sub (h 1)

theorem binary_modes {A : Chart} {u : Site} {s : ℕ → Batch} (hu : u ≠ 0)
    (hs : Fits A s) (ha : AllBinary A u s) : EvenDies s := by
  intro k hk
  exact recover_moment (2*k) (chart_circle hu hs ha) (by omega) (Sixth.probe_fourier_ne k)

end Eighth
