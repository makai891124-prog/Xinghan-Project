import PullProfile
import FreeMix
open Filter Topology Fourth
noncomputable section
namespace Eighth

variable {d : List ℂ → ℝ} {f : Circle → ℝ}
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


theorem bill_eq (A : Chart) (hk : ∀ i, Keeps A (b.v i)) (D : List Site → ℝ) (xs : List Site) :
    b.bill A D xs = b.lifted (unfoldFee A (liftFee D)) (xs.map (put A)) := by
  unfold bill lifted
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : readSite ∘ snap ∘ A.symm ∘ (b.v i * ·) ∘ put A = move A (b.v i) := by
    funext x
    simp [move,(hk i x).fix]
  simp only [unfoldFee,rounded, liftFee,List.map_map,he]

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
      x - y = (r : ℂ) * (w : ℂ) → |d [x,y] - r * f w| ≤ ε * r + B)
    (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    |b.lifted (d) [x,y] / (b.scale*r) - b.avg f w| ≤ ε + B / (b.scale*r) := by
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

theorem radial_error (ha : Approx d f) (hs : Tendsto (fun n => (s n).scale) atTop atTop)
    (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    Tendsto (fun n => (s n).lifted (d) [x,y] / ((s n).scale*r) - (s n).avg f w)
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨B,_,ha'⟩ := ha _ (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hs.eventually (eventually_gt_atTop (B / (ε/2) / r)))
  refine ⟨N,fun n hn' => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hb : B / ((s n).scale * r) < ε/2 := by
    rw [div_lt_iff₀ (mul_pos (s n).scale_pos hr), mul_comm (ε/2)]
    exact (div_lt_iff₀ (half_pos hε)).mp ((div_lt_iff₀ hr).mp (hN n hn'))
  exact lt_of_le_of_lt ((s n).batch_error ha' x y r w hr hw) (by linarith)


theorem histories_scaled (A : Chart) (hs : Tendsto (fun n => (s n).scale) atTop atTop)
    (mix : Mixes s) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℂ,
      Tendsto (fun n => (s n).lifted (unfoldFee A d) [x,y] / (s n).scale)
        atTop (𝓝 (c * dist x y)) := by
  obtain ⟨f,hf,hn,hp,he,ha⟩ := pulled A hd
  obtain ⟨c,hc,lim⟩ := mix f hf hn hp he
  refine ⟨c, hc, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    have hh := unfold_ok A hd
    simp only [fun n => ((s n).lifted_fee hh).diag x, zero_div, dist_self, mul_zero]
    exact tendsto_const_nhds
  have hnz := sub_ne_zero.mpr hxy
  have hr := norm_pos_iff.mpr hnz
  have hlim := radial_error ha hs x y ‖x-y‖
    (unitDir (x-y) hnz) hr (polar _ hnz).symm
  have hh := (hlim.add (lim (unitDir (x-y) hnz))).mul_const ‖x-y‖
  simp only [sub_add_cancel, zero_add, ← div_div, div_mul_cancel₀ _ hr.ne'] at hh
  rw [dist_eq_norm]
  exact hh

theorem chart_suffices {A : Chart} {u : Site} (hu : u ≠ 0) (fit : Fits A s)
    (hs : Tendsto (fun n => (s n).scale) atTop atTop) (h : EvenDies s) : Universal A u s := by
  intro D hd
  let g := unfoldFee A (liftFee D)
  obtain ⟨c,hc,lim⟩ := histories_scaled A hs (even_mixes h) hd.seed
  have hg : IsFee g := unfold_ok A hd.seed
  let F := fun (n : ℕ) (l : List ℂ) => (s n).lifted g l / ((s n).scale*c)
  have hf (n : ℕ) : IsFee (F n) := by
    unfold F
    simp_rw [div_eq_inv_mul]
    exact .scale _ (inv_nonneg.mpr (mul_pos (s n).scale_pos hc).le) ((s n).lifted_fee hg)
  have distlim (x y : ℂ) : Tendsto (fun n => F n [x,y]) atTop (𝓝 (dist x y)) := by
    simpa only [div_div,mul_div_cancel_left₀ _ hc.ne'] using (lim x y).div_const c
  have href : Tendsto (fun n => F n (([u,0] : List Site).map (put A))) atTop (𝓝 ‖put A u‖) := by
    simpa only [List.map_cons,List.map_nil,map_zero,dist_zero_right] using distlim (put A u) 0
  have hpu := norm_pos_iff.mpr (put_ne A hu)
  constructor
  · filter_upwards [href.eventually (lt_mem_nhds hpu)] with n hn
    rw [Batch.bill_eq _ A (fit n)]
    exact (div_pos_iff_of_pos_right (mul_pos (s n).scale_pos hc)).mp hn
  · intro xs
    apply ((tendsto_hull_all hf distlim (xs.map (put A))).div href hpu.ne').congr'
    filter_upwards with n
    rw [Batch.bill_eq _ A (fit n),Batch.bill_eq _ A (fit n)]
    exact div_div_div_cancel_right₀ (mul_pos (s n).scale_pos hc).ne' _ _

end Eighth
