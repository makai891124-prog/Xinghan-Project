import Grid
import Mixing
import Hull

open scoped ComplexConjugate
open Filter Topology
noncomputable section
namespace Fourth

variable {d : List ℂ → ℝ} {v : ℂ} {u : Circle} {f : Circle → ℝ}

theorem averaged_bound {ε R : ℝ}
    (approx : ∀ (x y : ℂ) (r : ℝ) (w : Circle), R ≤ r → x - y = (r : ℂ) * (w : ℂ) →
      |d [x,y] / r - f w| ≤ ε)
    (hv : 0 < ‖v‖) (hu : (‖v‖:ℂ) * (u:ℂ) = v)
    (n : ℕ) (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r)
    (hR : R ≤ ‖v‖^n * r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    |evolve v d n [x,y] / ((2*‖v‖)^n * r) - Mixing.avg u f n w| ≤ ε := by
  induction n generalizing x y r w with
  | zero =>
    simpa [evolve, Mixing.avg] using approx x y r w (by simpa using hR) hw
  | succ n ih =>
    have ht : R ≤ ‖v‖^n * (‖v‖ * r) := by rw [pow_succ, mul_assoc] at hR; exact hR
    have hm : (‖v‖ : ℂ) * (↑(u⁻¹) : ℂ) = conj v := by
      simpa only [Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal] using congrArg (conj : ℂ → ℂ) hu
    have left := ih (v*x) (v*y) (‖v‖*r) (w*u) (mul_pos hv hr) ht (by
      rw [← mul_sub, hw, Circle.coe_mul, Complex.ofReal_mul]
      nth_rw 1 [← hu]
      ring)
    have right := ih (conj v*x) (conj v*y) (‖v‖*r) (w*u⁻¹) (mul_pos hv hr) ht (by
      rw [← mul_sub, hw, Circle.coe_mul, Complex.ofReal_mul, ← hm]; ring)
    have av {a b c e : ℝ} (h1 : |a-b| ≤ ε) (h2 : |c-e| ≤ ε) :
        |(a+c)/2 - (b+e)/2| ≤ ε := by
      rw [abs_le] at *
      constructor <;> linarith
    have den : (2*‖v‖)^(n+1)*r = ((2*‖v‖)^n*(‖v‖*r))*2 := by rw [pow_succ]; ring
    simp only [evolve, List.map_cons, List.map_nil, Mixing.avg, den]
    rw [← div_div, add_div]
    exact av left right

theorem averaged_error
    (approx : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (x y : ℂ) (r : ℝ) (w : Circle),
      R ≤ r → x - y = (r : ℂ) * (w : ℂ) → |d [x,y] / r - f w| ≤ ε)
    (hv : 1 < ‖v‖) (hu : (‖v‖:ℂ) * (u:ℂ) = v)
    (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    Tendsto (fun n => evolve v d n [x,y] / ((2*‖v‖)^n*r) - Mixing.avg u f n w)
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := approx _ (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt hv).eventually (eventually_ge_atTop (R/r)))
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (averaged_bound hR (by linarith) hu n x y r w hr
    ((div_le_iff₀ hr).mp (hN n hn)) hw) (half_lt_self hε)

theorem scale_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℂ,
      Tendsto (fun n => evolve (step m) (rounded d) n [x,y] / (2*‖step m‖)^n)
        atTop (𝓝 (c * dist x y)) := by
  have hv := step_large hm
  have h0 : step m ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨f,hf,hn,hp,approx⟩ := hd.profile
  obtain ⟨c,hc,lim⟩ := Mixing.mix _ (no_resonance hm h0) f hf hn hp
  refine ⟨c, hc, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    have hh : IsFee (rounded d) := hd.fee.pull snap
    simp only [fun n => (hh.evol (step m) n).diag x, zero_div, dist_self, mul_zero]
    exact tendsto_const_nhds
  have hnz := sub_ne_zero.mpr hxy
  have hr := norm_pos_iff.mpr hnz
  have hlim := averaged_error approx hv (polar _ h0) x y ‖x-y‖
    (unitDir (x-y) hnz) hr (polar _ hnz).symm
  have hh := (hlim.add (lim (unitDir (x-y) hnz))).mul_const ‖x-y‖
  simp only [sub_add_cancel, zero_add, ← div_div, div_mul_cancel₀ _ hr.ne'] at hh
  rw [dist_eq_norm]
  exact hh

theorem scale_unit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun n => evolve (step m) (rounded d) n [1,0] / (2*‖step m‖)^n) atTop (𝓝 c) := by
  obtain ⟨c,hc,lim⟩ := scale_limit hm hd
  exact ⟨c,hc,by simpa using lim 1 0⟩

theorem price_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) (x y : ℂ) :
    Tendsto (fun n => price (step m) (rounded d) n [x,y]) atTop (𝓝 (dist x y)) := by
  obtain ⟨c,hc,lim⟩ := scale_limit hm hd
  have h1 := lim 1 0
  simp only [dist_zero_right, norm_one, mul_one] at h1
  have hp : 0 < ‖step m‖ := lt_trans zero_lt_one (step_large hm)
  have h := (lim x y).div h1 hc.ne'
  rw [mul_div_cancel_left₀ _ hc.ne'] at h
  apply h.congr'
  filter_upwards with n
  exact div_div_div_cancel_right₀ (show (2*‖step m‖)^n ≠ 0 by positivity) _ _

theorem unround (m : ℕ) (d : List ℂ → ℝ) (n : ℕ)
    (xs : List ℂ) (h : ∀ z ∈ xs, Grid z) :
    evolve (step m) (rounded d) n xs = evolve (step m) d n xs := by
  induction n generalizing xs with
  | zero =>
    have hh : xs.map snap = xs := List.map_congr_left (fun z hz => (h z hz).fix) |>.trans (List.map_id _)
    simp [evolve, rounded, hh]
  | succ n ih =>
    rw [evolve,evolve,ih _ (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact (step_grid m).mul (h a ha)), ih _ (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact (bar_grid m).mul (h a ha))]

theorem unit_grid : ∀ z ∈ ([1,0] : List ℂ), Grid z := by simp [grd1,grd0]

theorem positive_eventually {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) :
    ∀ᶠ n in atTop, 0 < evolve (step m) d n [1,0] := by
  obtain ⟨c,hc,lim⟩ := scale_unit hm hd
  filter_upwards [lim.eventually (lt_mem_nhds hc)] with n hn
  have hp : 0 < ‖step m‖ := lt_trans zero_lt_one (step_large hm)
  rw [← unround m d n _ unit_grid]
  have hh : 0 < evolve (step m) (rounded d) n [1,0] / (2*‖step m‖)^n := hn
  simpa using (lt_div_iff₀ (by positivity : 0 < (2*‖step m‖)^n)).mp hh

theorem polygon_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d)
    {xs : List ℂ} (hg : ∀ z ∈ xs, Grid z) {a : ℂ} {tail : List ℂ}
    (h : Presents xs a tail) :
    Tendsto (fun n => price (step m) d n xs) atTop (𝓝 (halfPerim a tail)) := by
  have hr : IsFee (rounded d) := hd.fee.pull snap
  have ht := tendsto_hull (fun n => hr.priced (step m) n) (price_limit hm hd) h
  simpa only [price, fun n => unround m d n _ hg, fun n => unround m d n _ unit_grid] using ht

theorem grid_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d)
    (xs : List ℂ) (hg : ∀ z ∈ xs, Grid z) :
    Tendsto (fun n => price (step m) d n xs) atTop (𝓝 (hullHalfPerim xs)) := by
  have hr : IsFee (rounded d) := hd.fee.pull snap
  have ht := tendsto_hull_all (fun n => hr.priced (step m) n) (price_limit hm hd) xs
  simpa only [price, fun n => unround m d n _ hg, fun n => unround m d n _ unit_grid] using ht

end Fourth
