import History

open Fourth Filter Topology MeasureTheory
noncomputable section
namespace Sixth

/- The two threshold families are repeated twice and four times by measuring
   integer thresholds after multiplication by 2 and 4. Every singleton gets
   one row. The resulting charge is exactly twice the price in Report V. -/
abbrev GateIndex := Fifth.Gates ⊕ Site

local instance : MeasurableSingletonClass Fifth.Gates := by
  constructor
  intro a
  exact measurableSet_sum_iff.mpr
    ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩

local instance : MeasurableSingletonClass GateIndex := by
  constructor
  intro a
  exact measurableSet_sum_iff.mpr
    ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩

def singletonTest (a x : Site) : Bool := decide (a = x)
def scaledTest : Fifth.Gates → Site → Bool :=
  Sum.elim (Fifth.gate (fun x => 2*x.1)) (Fifth.gate (fun x => 4*x.2))
def gateTests : GateIndex → Site → Bool := Sum.elim scaledTest singletonTest
def gateFee := charge Measure.count gateTests
def probeExt (z : ℂ) : ℝ := |z.re| + 2 * |z.im|

private theorem single_price (x y : Site) :
    HasSum (fun j => cut (singletonTest j) [x,y]) (if x = y then 0 else (2:ℝ)) := by
  by_cases h : x = y
  · subst y; simp [cut]
  rw [ite_eq_right h]
  have hx : cut (singletonTest x) [x,y] = 1 := by
    unfold cut
    exact ite_eq_left ⟨x, by simp, y, by simp, by simp [singletonTest,h]⟩
  have hy : cut (singletonTest y) [x,y] = 1 := by
    unfold cut
    exact ite_eq_left ⟨x, by simp, y, by simp, by simp [singletonTest,Ne.symm h]⟩
  have hh : ∑ j ∈ ({x,y} : Finset Site), cut (singletonTest j) [x,y] = 2 := by
    rw [Finset.sum_insert (by simpa using h),Finset.sum_singleton,hx,hy,one_add_one_eq_two]
  rw [← hh]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp at hj
  simp [cut,singletonTest,hj.1,hj.2]

private theorem scaled_price (x y : Site) :
    HasSum (fun j => cut (scaledTest j) [x,y]) (2 * probeExt (embed x - embed y)) := by
  have he : |((2*x.1:ℤ):ℝ) - ((2*y.1:ℤ):ℝ)| + |((4*x.2:ℤ):ℝ) - ((4*y.2:ℤ):ℝ)| =
      2 * probeExt (embed x - embed y) := by
    simp [probeExt,embed,← mul_sub,abs_mul]
    ring
  rw [← he]
  exact HasSum.sum (f := fun j => cut (scaledTest j) [x,y])
    (Fifth.gates_sum (fun a => 2*a.1) x y)
    (Fifth.gates_sum (fun a => 4*a.2) x y)

theorem gate_sum (x y : Site) :
    HasSum (fun j => cut (gateTests j) [x,y])
      (2 * probeExt (embed x - embed y) + if x = y then 0 else 2) :=
  HasSum.sum (f := fun j => cut (gateTests j) [x,y]) (scaled_price x y) (single_price x y)

theorem gate_integrable (x y : Site) :
    Integrable (fun j => cut (gateTests j) [x,y]) Measure.count :=
  integrable_count_iff.mpr (gate_sum x y).summable.norm

theorem gate_pair (x y : Site) :
    gateFee [x,y] = 2 * probeExt (embed x - embed y) + if x = y then 0 else 2 := by
  unfold gateFee charge
  rw [integral_countable (gate_integrable x y)]
  simpa [measureReal_def] using (gate_sum x y).tsum_eq

theorem gate_ok : Admissible gateFee := by
  refine ⟨IsFee.integral _ _ gate_integrable, ?_, ?_⟩
  · intro x y
    rw [gate_pair,gate_pair,emb0,sub_zero,emb_sub]
    simp [sub_eq_zero]
  · refine ⟨(1,0),2,by norm_num,?_⟩
    have lim : Tendsto (fun n : ℕ => 2 + (2:ℝ)/n) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2:ℝ))).add
        ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have nz : n • ((1,0) : Site) ≠ 0 := by
      simp [hn.ne']
    rw [gate_pair,emb0,sub_zero,emb_nsmul,emb1,ite_eq_right nz]
    simp [probeExt,nsmul_eq_mul,add_div,hn.ne']

theorem probeExt_lip (x y : ℂ) : |probeExt x - probeExt y| ≤ 3*‖x-y‖ := by
  have hr := (abs_abs_sub_abs_le_abs_sub x.re y.re).trans (Complex.abs_re_le_norm (x-y))
  have hi := (abs_abs_sub_abs_le_abs_sub x.im y.im).trans (Complex.abs_im_le_norm (x-y))
  unfold probeExt
  rw [abs_le] at *
  constructor <;> linarith

theorem probeExt_scale (r : ℝ) (hr : 0 ≤ r) (x : ℂ) :
    probeExt ((r:ℂ)*x) = r * probeExt x := by
  simp [probeExt,abs_mul,abs_of_nonneg hr]
  ring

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

private theorem gate_transformed (b : Batch) (x : Site) (hx : embed x ≠ 0) (i : Fin b.size) :
    gateFee [(readSite (b.v i * embed x)),(readSite (b.v i * embed 0))] =
      2 * (‖b.v i‖ * probeExt (embed x * (b.u i : ℂ))) + 2 := by
  rw [gate_pair,emb0,mul_zero]
  have hv := emb_read ((b.grid i).mul (emb_grd x))
  have h0 := emb_read grd0
  have hne : readSite (b.v i * embed x) ≠ readSite 0 := by
    intro he
    exact mul_ne_zero (b.nz i) hx (hv.symm.trans ((congrArg embed he).trans h0))
  rw [ite_eq_right hne,hv,h0,sub_zero,← probeExt_scale _ (norm_nonneg _)]
  rw [mul_left_comm _ (embed x),Batch.u,polar,mul_comm (embed x)]

theorem gate_bill (b : Batch) (x : Site) (hx : embed x ≠ 0) :
    b.bill gateFee [x,0] = 2 * b.scale * gateLinear b (embed x) + 2 := by
  unfold Batch.bill gateLinear
  simp only [List.map_cons,List.map_nil,gate_transformed b x hx]
  have hm : (2:ℝ) = ∑ i, b.w i * 2 := by rw [← Finset.sum_mul,b.mass,one_mul]
  rw [Finset.mul_sum, show (∑ i, 2 * b.scale * (b.q i * probeExt (embed x * (b.u i : ℂ)))) + 2 =
      _ from congrArg (fun c => (∑ i, 2 * b.scale * (b.q i * probeExt (embed x * (b.u i : ℂ)))) + c) hm,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Batch.q]
  have hs := b.scale_pos.ne'
  field_simp

theorem gate_ref (b : Batch) :
    b.bill gateFee reference = 2 * b.scale * b.avg probe 1 + 2 := by
  rw [reference,gate_bill _ _ (by simp [emb1]),emb1,gate_linear_one]

theorem gate_double (b : Batch) :
    b.bill gateFee [(2,0),0] = 2 * b.bill gateFee reference - 2 := by
  have h2 : embed (2,0) = (↑(2:ℝ):ℂ) * (↑(1:Circle):ℂ) := by simp [embed]
  rw [gate_bill _ _ (by rw [h2]; norm_num),h2,gate_scale _ _ (by norm_num),gate_ref]
  ring

theorem gate_growth {s : ℕ → Batch} (h : Pairs s gateFee) :
    Tendsto (fun n => (s n).scale) atTop atTop := by
  have lim := h.2 (2,0)
  have h2 : ‖embed (2,0)‖ = 2 := by simp [embed]
  rw [h2] at lim
  have small : Tendsto (fun n => ((s n).bill gateFee reference)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,h.1.mono (fun n hn => inv_pos.mpr hn)⟩
    have hp := ((tendsto_const_nhds (x := (2:ℝ))).sub lim).div_const 2
    rw [sub_self,zero_div] at hp
    apply hp.congr'
    filter_upwards [h.1] with n hn
    rw [gate_double]
    field_simp
    ring
  have large : Tendsto (fun n => (s n).bill gateFee reference) atTop atTop := by
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp small
  refine tendsto_atTop.mpr fun T => ?_
  filter_upwards [large.eventually (eventually_ge_atTop (6*T+2))] with n hn
  rw [gate_ref] at hn
  linarith [mul_le_mul_of_nonneg_left (gate_avg_bound (s n) 1) (s n).scale_pos.le]

/-- A fixed grid sample chosen once for a prescribed tolerance detects the mode
    fluctuation at any direction. No distributional assumption on the paths. -/
theorem gate_circle {s : ℕ → Batch} (h : Pairs s gateFee) (z : Circle) :
    Tendsto (fun n => (s n).avg probe z - (s n).avg probe 1) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  let r : ℝ := 21 / ε + 3
  have hr : 2 < r := by
    unfold r
    linarith [show 0 < 21/ε by positivity]
  have hr0 : 0 < r := by linarith
  have hre : 21 < r * ε := by
    unfold r
    rw [add_mul,div_mul_cancel₀ _ hε.ne']
    linarith
  let y := (r:ℂ) * (z:ℂ)
  let x := readSite y
  have he : ‖embed x - (r:ℂ)*(z:ℂ)‖ ≤ 2 := snap_error y
  have hd : |‖embed x‖ - r| ≤ 2 := by
    have hb := (abs_norm_sub_norm_le (embed x) ((r:ℂ)*(z:ℂ))).trans he
    simpa [norm_mul,abs_of_pos hr0] using hb
  have hx : embed x ≠ 0 := by
    intro hh
    rw [hh,norm_zero,zero_sub,abs_neg,abs_of_pos hr0] at hd
    exact hr.not_ge hd
  filter_upwards [h.1,Metric.tendsto_nhds.mp (h.2 x) 1 one_pos,
    (gate_growth h).eventually (eventually_ge_atTop r)] with n hn hp hL
  rw [Real.dist_eq] at hp
  have hq := (abs_sub_le _ _ _).trans (add_le_add hp.le hd)
  have ha := mul_le_mul_of_nonneg_right hq hn.le
  rw [← abs_of_pos hn, ← abs_mul, sub_mul,abs_of_pos hn,div_mul_cancel₀ _ hn.ne',
      gate_bill _ _ hx,gate_ref] at ha
  have hm := (gate_lip (s n) (embed x) ((r:ℂ)*(z:ℂ))).trans
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))
  rw [gate_scale _ _ hr0.le] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (s n).scale_pos.le
  rw [← abs_of_pos (s n).scale_pos, ← abs_mul,abs_of_pos (s n).scale_pos] at hm'
  have hb := mul_le_mul_of_nonneg_left (gate_avg_bound (s n) 1) (s n).scale_pos.le
  rw [Real.dist_eq,sub_zero,← mul_lt_mul_iff_right₀ hr0]
  refine lt_trans ?_ hre
  rw [← mul_lt_mul_iff_right₀ (s n).scale_pos, ← abs_of_pos hr0, ← abs_mul, 
      ← abs_of_pos (s n).scale_pos, ← abs_mul,abs_of_pos (s n).scale_pos,abs_lt]
  rw [abs_le] at ha hm'
  constructor <;> linarith

end Sixth
