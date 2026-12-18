import History

open Filter Topology Fourth
noncomputable section
namespace Sixth

variable {d : List ℂ → ℝ} {f : Circle → ℝ}

def DirectionProfile (d : List ℂ → ℝ) (f : Circle → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (x y : ℂ) (r : ℝ) (w : Circle),
    R ≤ r → x - y = (r : ℂ) * (w : ℂ) → |rounded d [x,y] / r - f w| ≤ ε

/-- Reversing a pair in the rounded instrument swaps its two answers. -/
theorem profile_even (hd : Seed d) (ha : DirectionProfile d f) (w : Circle) :
    f (-w) = f w := by
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨R,hR⟩ := ha _ (show 0 < |f (-w) - f w| / 3 by positivity)
  have h₁ := hR ((R:ℂ)*(w:ℂ)) 0 R w le_rfl (sub_zero _)
  have h₂ := hR 0 ((R:ℂ)*(w:ℂ)) R (-w) le_rfl (by simp)
  have hg : IsFee (rounded d) := hd.fee.pull snap
  rw [hg.sym 0] at h₂
  have hx := abs_sub_le (f (-w)) (rounded d [(R:ℂ)*(w:ℂ),0] / R) (f w)
  rw [abs_sub_comm (f (-w)) (rounded d [(R:ℂ)*(w:ℂ),0] / R)] at hx
  linarith

/-- A single additive allowance per path controls all short radii. -/
theorem affine_error (hd : Seed d) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (ha : DirectionProfile d f) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x y : ℂ) (r : ℝ) (w : Circle), 0 < r →
      x - y = (r : ℂ) * (w : ℂ) →
      |rounded d [x,y] - r * f w| ≤ ε * r + B := by
  obtain ⟨C,hC,bound⟩ := hd.bound
  obtain ⟨M,hM⟩ := (isCompact_range hf).bddAbove
  have hM0 : 0 ≤ M := (hn 1).trans (hM (Set.mem_range_self 1))
  obtain ⟨R,hR⟩ := ha ε hε
  let B := C*(|R|+4) + |R| * M
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun x y r w hr hw => ?_⟩
  rcases le_total R r with hl|hs
  · have h := hR x y r w hl hw
    have he := mul_le_mul_of_nonneg_right h hr.le
    rw [show |rounded d [x,y] / r - f w| * r = |rounded d [x,y] / r - f w| * |r| by
      rw [abs_of_pos hr]] at he
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hr.ne', mul_comm (f w)] at he
    exact he.trans (le_add_of_nonneg_right hB.le)
  · have hh : ‖snap x - snap y - (x-y)‖ ≤ 4 := by
      rw [show snap x - snap y - (x-y) = (snap x - x) - (snap y - y) by abel]
      exact (norm_sub_le _ _).trans (by linarith [snap_error x, snap_error y])
    have hw' : ‖x-y‖ = r := by
      rw [hw,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have hdist : ‖snap x - snap y‖ ≤ |R| + 4 := by
      linarith [norm_sub_norm_le (snap x - snap y) (x-y), le_abs_self R]
    have hb : rounded d [x,y] ≤ C*(|R|+4) := by
      change d [snap x,snap y] ≤ _
      rw [hd.inv _ _ (snap_mem x) (snap_mem y)]
      exact (bound _ ((snap_mem x).sub (snap_mem y))).trans
        (mul_le_mul_of_nonneg_left hdist hC.le)
    have hc := mul_le_mul (hs.trans (le_abs_self R)) (hM (Set.mem_range_self w)) (hn w)
      (abs_nonneg R)
    have hg : IsFee (rounded d) := hd.fee.pull snap
    have hb0 := hg.nn [x,y]
    rw [abs_le]
    unfold B
    constructor <;> linarith [mul_nonneg hr.le (hn w),mul_nonneg hr.le hε.le]

namespace Batch
variable (b : Batch)

def lifted (d : List ℂ → ℝ) (xs : List ℂ) : ℝ :=
  ∑ i, b.w i * d (xs.map (b.v i * ·))

theorem lifted_fee (hd : IsFee d) : IsFee (b.lifted d) := by
  suffices ∀ S : Finset (Fin b.size),
      IsFee (fun xs => ∑ i ∈ S, b.w i * d (xs.map (b.v i * ·))) from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (.scale _ (b.nn i) (hd.pull (b.v i * ·))) ih

theorem bill_eq (D : List Site → ℝ) (xs : List Site) :
    b.bill D xs = b.lifted (rounded (liftFee D)) (xs.map embed) := by
  unfold bill lifted
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : readSite ∘ snap ∘ (b.v i * ·) ∘ embed =
      fun x => readSite (b.v i * embed x) := by
    funext x
    simp [((b.grid i).mul (emb_grd x)).fix]
  simp only [rounded, liftFee,List.map_map,he]

theorem mapped (i : Fin b.size) (x y : ℂ) (r : ℝ) (w : Circle)
    (hw : x-y = (r:ℂ)*(w:ℂ)) :
    b.v i * x - b.v i * y = ((‖b.v i‖*r:ℝ):ℂ) * (↑(w*b.u i) : ℂ) := by
  rw [← mul_sub,hw,Circle.coe_mul,Complex.ofReal_mul]
  have he : (‖b.v i‖:ℂ) * (b.u i:ℂ) = b.v i := polar _ _
  nth_rw 1 [← he]
  ring

theorem avg_scaled (f : Circle → ℝ) (w : Circle) (r : ℝ) :
    b.avg f w * (b.scale*r) = ∑ i, b.w i * ((‖b.v i‖ * r) * f (w * b.u i)) := by
  rw [avg,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold q
  have hs := b.scale_pos.ne'
  field_simp

theorem sum_scaled (ε r B : ℝ) :
    (∑ i, b.w i * (ε * (‖b.v i‖ * r) + B)) = ε * (b.scale*r) + B := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, b.mass, one_mul]
  unfold scale
  rw [Finset.sum_mul, Finset.mul_sum, add_left_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem batch_error {ε B : ℝ} (ha : ∀ (x y : ℂ) (r : ℝ) (w : Circle), 0 < r →
      x - y = (r : ℂ) * (w : ℂ) → |rounded d [x,y] - r * f w| ≤ ε * r + B)
    (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    |b.lifted (rounded d) [x,y] / (b.scale*r) - b.avg f w| ≤ ε + B / (b.scale*r) := by
  have hsr := mul_pos b.scale_pos hr
  rw [div_sub' hsr.ne',mul_comm (b.scale*r) (b.avg f w),abs_div,abs_of_pos hsr,div_le_iff₀ hsr,add_mul,
      div_mul_cancel₀ _ hsr.ne', b.avg_scaled f w r, ← b.sum_scaled ε r B,lifted,
      ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [List.map_cons,List.map_nil,← mul_sub, abs_mul, abs_of_nonneg (b.nn i)]
  exact mul_le_mul_of_nonneg_left (ha _ _ _ _ (mul_pos (norm_pos_iff.mpr (b.nz i)) hr)
    (b.mapped i x y r w hw)) (b.nn i)

end Batch

variable {s : ℕ → Batch}

theorem radial_error (hd : Seed d) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (ha : DirectionProfile d f) (hs : Tendsto (fun n => (s n).scale) atTop atTop)
    (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    Tendsto (fun n => (s n).lifted (rounded d) [x,y] / ((s n).scale*r) - (s n).avg f w)
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨B,_,ha'⟩ := affine_error hd hf hn ha _ (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hs.eventually (eventually_gt_atTop (B / (ε/2) / r)))
  refine ⟨N,fun n hn' => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hb : B / ((s n).scale * r) < ε/2 := by
    rw [div_lt_iff₀ (mul_pos (s n).scale_pos hr), mul_comm (ε/2)]
    exact (div_lt_iff₀ (half_pos hε)).mp ((div_lt_iff₀ hr).mp (hN n hn'))
  exact lt_of_le_of_lt ((s n).batch_error ha' x y r w hr hw) (by linarith)

theorem histories_scaled (hs : Tendsto (fun n => (s n).scale) atTop atTop) (mix : Mixes s) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℂ,
      Tendsto (fun n => (s n).lifted (rounded d) [x,y] / (s n).scale)
        atTop (𝓝 (c * dist x y)) := by
  obtain ⟨f,hf,hn,hp,approx⟩ := hd.profile
  obtain ⟨c,hc,lim⟩ := mix f hf hn hp (profile_even hd approx)
  refine ⟨c, hc, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    have hh : IsFee (rounded d) := hd.fee.pull snap
    simp only [fun n => ((s n).lifted_fee hh).diag x, zero_div, dist_self, mul_zero]
    exact tendsto_const_nhds
  have hnz := sub_ne_zero.mpr hxy
  have hr := norm_pos_iff.mpr hnz
  have hlim := radial_error hd hf hn approx hs x y ‖x-y‖
    (unitDir (x-y) hnz) hr (polar _ hnz).symm
  have hh := (hlim.add (lim (unitDir (x-y) hnz))).mul_const ‖x-y‖
  simp only [sub_add_cancel, zero_add, ← div_div, div_mul_cancel₀ _ hr.ne'] at hh
  rw [dist_eq_norm]
  exact hh

theorem history_suffices (hs : Tendsto (fun n => (s n).scale) atTop atTop) (mix : Mixes s) : Universal s := by
  intro D hd
  let g := rounded (liftFee D)
  obtain ⟨c,hc,h⟩  := histories_scaled hs mix hd.seed
  have h1 : Tendsto (fun n => (s n).lifted g [1,0] / (s n).scale) atTop (𝓝 c) := by
    simpa only [dist_zero_right,norm_one,mul_one] using h 1 0
  have hg : IsFee g := hd.seed.fee.pull snap
  let F := fun (n : ℕ) (l : List ℂ) => (s n).lifted g l / (s n).lifted g [1,0]
  have hf (n : ℕ) : IsFee (F n) := by
    unfold F
    simp_rw [div_eq_inv_mul]
    have hm := (s n).lifted_fee hg
    exact .scale _ (inv_nonneg.mpr (hm.nn [1,0])) hm
  have hd' (x y : ℂ) : Tendsto (fun n => F n [x,y]) atTop (𝓝 (dist x y)) := by
    have ht := (h x y).div h1 hc.ne'
    rw [mul_div_cancel_left₀ _ hc.ne'] at ht
    apply ht.congr'
    filter_upwards with n
    exact div_div_div_cancel_right₀ ((s n).scale_pos).ne' _ _
  constructor
  · simp only [Batch.bill_eq,refmap]
    filter_upwards [h1.eventually (lt_mem_nhds hc)] with n hn
    have hh : 0 < (s n).lifted g [1,0] / (s n).scale := hn
    simpa only [zero_mul] using (lt_div_iff₀ ((s n).scale_pos)).mp hh
  · intro xs
    simp only [Batch.bill_eq,refmap]
    exact tendsto_hull_all hf hd' (xs.map embed)

end Sixth


