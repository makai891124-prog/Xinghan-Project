import Integer

/-!
# One price per distinct transformation

At depth `n` the commuting complex maps give precisely the `n+1` products
`v^k * conj(v)^(n-k)`. The sum below assigns unit weight to each product.
Raw prices are evaluated on grid points. Rounded prices are auxiliary
extensions to the whole plane used in the convex-hull argument.
-/

open scoped ComplexConjugate
open Filter Topology
noncomputable section

namespace Fourth
namespace Distinct

def route (v : ℂ) (n k : ℕ) : ℂ := v^k * (conj v)^(n-k)

/-- The set of all multipliers obtained by choosing either branch `n` times. -/
def reachable (v : ℂ) : ℕ → Set ℂ
  | 0 => {1}
  | n + 1 => (v * ·) '' reachable v n ∪ (conj v * ·) '' reachable v n

theorem mem_reachable_iff (v : ℂ) (n : ℕ) (a : ℂ) :
    a ∈ reachable v n ↔ ∃ k ≤ n, route v n k = a := by
  induction n generalizing a with
  | zero => simp [reachable, route, eq_comm]
  | succ n ih =>
    have hp (k : ℕ) : route v (n+1) (k+1) = v * route v n k := by
      rw [route, route, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    have hm (k : ℕ) (hk : k ≤ n) : route v (n+1) k = conj v * route v n k := by
      rw [route, route, Nat.succ_sub hk, pow_succ', mul_left_comm]
    rw [reachable]
    constructor
    · rintro (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
      · obtain ⟨k,hk,rfl⟩ := (ih b).mp hb
        exact ⟨k+1, Nat.succ_le_succ hk, hp k⟩
      · obtain ⟨k,hk,rfl⟩ := (ih b).mp hb
        exact ⟨k, Nat.le_succ_of_le hk, hm k hk⟩
    · rintro ⟨k,hk,rfl⟩
      cases k with
      | zero =>
        exact Or.inr ⟨_, (ih _).mpr ⟨0, Nat.zero_le n, rfl⟩, (hm 0 (Nat.zero_le n)).symm⟩
      | succ k =>
        exact Or.inl ⟨_, (ih _).mpr ⟨k, Nat.le_of_succ_le_succ hk, rfl⟩, (hp k).symm⟩

def total (v : ℂ) (d : List ℂ → ℝ) (n : ℕ) (xs : List ℂ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), d (xs.map (route v n k * ·))

def price (v : ℂ) (d : List ℂ → ℝ) (n : ℕ) (xs : List ℂ) : ℝ :=
  total v d n xs / total v d n [1,0]

private theorem even_factor (u : Circle) {n k : ℕ} (hk : k ≤ n) :
    (u⁻¹)^n * (u^2)^k = u^k * (u⁻¹)^(n-k) := by
  rw [pow_sub _ hk, inv_pow, inv_pow, inv_inv, ← pow_mul, two_mul, pow_add]
  ac_rfl

theorem route_polar (v : ℂ) (hv : v ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    route v n k = ((‖v‖^n : ℝ) : ℂ) *
      (↑(((unitDir v hv)⁻¹)^n * (unitDir v hv ^ 2)^k) : ℂ) := by
  let u := unitDir v hv
  have he : (‖v‖ : ℂ) * (↑(u⁻¹) : ℂ) = conj v := by
    rw [Circle.coe_inv_eq_conj]
    have ht := congrArg (fun x : ℂ => conj x) (polar v hv)
    simpa only [map_mul, Complex.conj_ofReal] using ht
  calc
    route v n k = ((‖v‖ : ℂ) * (u : ℂ))^k * ((‖v‖ : ℂ) * (↑(u⁻¹) : ℂ))^(n-k) := by
      rw [he, polar v hv]; rfl
    _ = _ := by
      rw [even_factor _ hk, Circle.coe_mul, Circle.coe_pow, Circle.coe_pow, Complex.ofReal_pow,
        mul_pow, mul_pow, ← Nat.add_sub_of_le hk]
      rw [Nat.add_sub_cancel_left, pow_add]
      ac_rfl

/-- The products indexed by `0,…,n` are pairwise different. -/
theorem route_inj {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    Set.InjOn (route (step m) n) (↑(Finset.range (n+1)) : Set ℕ) := by
  have hv : step m ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (step_large hm))
  intro j hj k hk he
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [route_polar _ hv hj', route_polar _ hv hk'] at he
  have h := mul_left_cancel₀ (by simp [hv] : ((‖step m‖^n : ℝ) : ℂ) ≠ 0) he
  apply Mixing.distinct_endpoints _ (no_resonance hm hv) n 1
  simp only [one_mul]
  exact Circle.coe_injective h

private theorem grid_pow {z : ℂ} (hz : Grid z) (k : ℕ) : Grid (z^k) := by
  induction k with
  | zero => simpa using grd1
  | succ k ih => rw [pow_succ]; exact ih.mul hz

theorem route_grid (m n k : ℕ) : Grid (route (step m) n k) :=
  (grid_pow (step_grid m) k).mul (grid_pow (bar_grid m) (n-k))

theorem total_grid {d : List ℂ → ℝ} {xs : List ℂ} (hg : ∀ x ∈ xs, Grid x) (m n : ℕ) :
    total (step m) (rounded d) n xs = total (step m) d n xs := by
  unfold total
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold rounded
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun x hx => ((route_grid m n k).mul (hg x hx)).fix)

theorem total_fee {d : List ℂ → ℝ} (hd : IsFee d) (v : ℂ) (n : ℕ) : IsFee (total v d n) := by
  suffices ∀ N : ℕ, IsFee (fun xs => ∑ k ∈ Finset.range N, d (xs.map (route v n k * ·))) from
    this (n+1)
  intro N
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact .zero
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact .add ih (hd.pull (route v n N * ·))

theorem price_fee {d : List ℂ → ℝ} (hd : IsFee d) (v : ℂ) (n : ℕ) : IsFee (price v d n) := by
  have ht := total_fee hd v n
  unfold price
  simp_rw [div_eq_inv_mul]
  exact .scale _ (inv_nonneg.mpr (ht.nn [1,0])) ht

private theorem route_sub {v x y : ℂ} (hv : v ≠ 0) (hxy : x-y ≠ 0)
    {n k : ℕ} (hk : k ≤ n) :
    route v n k * x - route v n k * y = ((‖v‖^n * ‖x-y‖ : ℝ) : ℂ) *
      (↑(unitDir (x-y) hxy * (unitDir v hv)⁻¹^n * (unitDir v hv ^ 2)^k) : ℂ) := by
  rw [← mul_sub, route_polar v hv hk, Complex.ofReal_mul, mul_assoc (unitDir (x-y) hxy),
    Circle.coe_mul (unitDir (x-y) hxy)]
  rw [show ((‖v‖^n : ℝ) : ℂ) * ↑(((unitDir v hv)⁻¹)^n * (unitDir v hv ^ 2)^k) * (x-y) =
      ((‖v‖^n : ℝ) : ℂ) * ↑(((unitDir v hv)⁻¹)^n * (unitDir v hv ^ 2)^k) *
      ((‖x-y‖ : ℂ) * (unitDir (x-y) hxy : ℂ)) by rw [polar]]
  ac_rfl

private theorem mean_bound {n : ℕ} (a b : ℕ → ℝ) (ε : ℝ)
    (hf : ∀ k ≤ n, |a k - b k| ≤ ε) :
    |(∑ k ∈ Finset.range (n+1), a k) / ((n : ℝ)+1) -
      (∑ k ∈ Finset.range (n+1), b k) / ((n : ℝ)+1)| ≤ ε := by
  have hp : (0 : ℝ) < n+1 := by positivity
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm ε]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.range (n+1)) (g := fun _ => ε)
    (fun k hk => hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  simpa using hh

variable {d : List ℂ → ℝ}

private theorem approx_limit {f : Circle → ℝ} {v : ℂ} (hv : 1 < ‖v‖) (hv0 : v ≠ 0)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (x y : ℂ) (r : ℝ) (w : Circle),
      R ≤ r → x - y = (r : ℂ) * (w : ℂ) → |d [x,y] / r - f w| ≤ ε)
    (x y : ℂ) (hxy : x-y ≠ 0) :
    Tendsto (fun n : ℕ => total v d n [x,y] / (((n:ℝ)+1) * ‖v‖^n * ‖x-y‖) -
      Mixing.distinctAvg (unitDir v hv0) f n (unitDir (x-y) hxy)) atTop (𝓝 0) := by
  have hr := norm_pos_iff.mpr hxy
  refine Metric.tendsto_atTop.mpr (fun ε hε => ?_)
  obtain ⟨R,hR⟩ := approx _ (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((tendsto_pow_atTop_atTop_of_one_lt hv).atTop_mul_const
    hr).eventually (eventually_ge_atTop R))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  let a (k : ℕ) := d [route v n k * x, route v n k * y] / (‖v‖^n * ‖x-y‖)
  let b (k : ℕ) := f (unitDir (x-y) hxy * (unitDir v hv0)⁻¹^n * (unitDir v hv0 ^ 2)^k)
  have hab (k : ℕ) (hk : k ≤ n) : |a k - b k| ≤ ε/2 :=
    hR _ _ _ _ (hN n hn) (route_sub hv0 hxy hk)
  have ht := (mean_bound a b _ hab).trans_lt (half_lt_self hε)
  unfold a at ht
  rw [← Finset.sum_div, div_div, mul_comm (‖v‖^n * ‖x-y‖), ← mul_assoc] at ht
  exact ht

theorem scale_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℂ,
      Tendsto (fun n : ℕ => total (step m) (rounded d) n [x,y] /
        (((n:ℝ)+1) * ‖step m‖^n)) atTop (𝓝 (c * dist x y)) := by
  have hv := step_large hm
  have h0 : step m ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  obtain ⟨f, hf, hn, hp, approx⟩ := hd.profile
  obtain ⟨c, hc, lim⟩ := Mixing.mix_both _ (no_resonance hm h0) f hf hn hp
  refine ⟨c, hc, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    have hh : IsFee (rounded d) := hd.fee.pull snap
    simp only [fun n => (total_fee hh (step m) n).diag x, zero_div, dist_self, mul_zero]
    exact tendsto_const_nhds
  have hnz := sub_ne_zero.mpr hxy
  have hr := norm_pos_iff.mpr hnz
  have hlim := approx_limit hv h0 approx x y hnz
  have hh := (hlim.add (lim (fun _ => unitDir (x-y) hnz)).2).mul_const ‖x-y‖
  simp only [sub_add_cancel, zero_add, ← div_div, div_mul_cancel₀ _ hr.ne'] at hh
  rw [dist_eq_norm]
  simpa only [div_div] using hh

theorem price_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) (x y : ℂ) :
    Tendsto (fun n => price (step m) (rounded d) n [x,y]) atTop (𝓝 (dist x y)) := by
  obtain ⟨c, hc, lim⟩ := scale_limit hm hd
  have h1 := lim 1 0
  simp only [dist_zero_right, norm_one, mul_one] at h1
  have hp : 0 < ‖step m‖ := lt_trans zero_lt_one (step_large hm)
  have h := (lim x y).div h1 hc.ne'
  have ne (n : ℕ) : ((n:ℝ)+1) * ‖step m‖^n ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hc.ne'] at h
  exact h.congr (fun n => div_div_div_cancel_right₀ (ne n) _ _)

private theorem units_grid : ∀ z ∈ ([1,0] : List ℂ), Grid z := by simp [grd1,grd0]

theorem positive_eventually {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) :
    ∀ᶠ n in atTop, 0 < total (step m) d n [1,0] := by
  obtain ⟨c, hc, lim⟩ := scale_limit hm hd
  have h1 := lim 1 0
  simp only [dist_zero_right, norm_one, mul_one] at h1
  filter_upwards [h1.eventually (lt_mem_nhds hc)] with n hn
  rw [← total_grid units_grid m n]
  have hp : 0 < ‖step m‖ := zero_lt_one.trans (step_large hm)
  exact (div_pos_iff_of_pos_right (by positivity : 0 < ((n:ℝ)+1) * ‖step m‖^n)).mp hn

theorem polygon_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d)
    {xs : List ℂ} (hg : ∀ z ∈ xs, Grid z) {a : ℂ} {tail : List ℂ}
    (h : Presents xs a tail) :
    Tendsto (fun n => price (step m) d n xs) atTop (𝓝 (halfPerim a tail)) := by
  have hr : IsFee (rounded d) := hd.fee.pull snap
  have ht := tendsto_hull (fun n => price_fee hr (step m) n) (price_limit hm hd) h
  refine ht.congr (fun n => ?_)
  rw [price, price, total_grid hg m n, total_grid units_grid m n]

/-- The distinct and word counts have the very same leading constant. -/
theorem common_unit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n => evolve (step m) d n [1,0] / (2*‖step m‖)^n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => total (step m) d n [1,0] / (((n:ℝ)+1)*‖step m‖^n))
        atTop (𝓝 c) := by
  have hv := step_large hm
  have h0 : step m ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  obtain ⟨f, hf, hn, hp, approx⟩ := hd.profile
  obtain ⟨c, hc, lim⟩ := Mixing.mix_both _ (no_resonance hm h0) f hf hn hp
  have hxy : (1:ℂ)-0 ≠ 0 := by simp
  have hr := norm_pos_iff.mpr hxy
  obtain ⟨h₁,h₂⟩ := lim (fun _ => unitDir (1-0) hxy)
  have e₁ := averaged_error approx hv (polar _ h0) 1 0 _ _ hr (polar _ hxy).symm
  have e₂ := approx_limit hv h0 approx 1 0 hxy
  refine ⟨c,hc,?_,?_⟩
  · simpa only [sub_add_cancel, zero_add, sub_zero, norm_one, mul_one,
      fun n => unround m d n _ units_grid] using e₁.add h₁
  · simpa only [sub_add_cancel, zero_add, sub_zero, norm_one, mul_one,
      fun n => total_grid (d := d) units_grid m n] using e₂.add h₂

/-- One charge per distinct transformation gives the same limiting perimeter. -/
theorem grid_limit {m : ℕ} (hm : 2 ≤ m) (hd : Seed d) (xs : List ℂ)
    (hg : ∀ z ∈ xs, Grid z) :
    Tendsto (fun n => price (step m) d n xs) atTop (𝓝 (hullHalfPerim xs)) := by
  have hr : IsFee (rounded d) := hd.fee.pull snap
  have ht := tendsto_hull_all (fun n => price_fee hr (step m) n) (price_limit hm hd) xs
  refine ht.congr (fun n => ?_)
  rw [price, price, total_grid hg m n, total_grid units_grid m n]

/-- A canonical representative of a transformation, computed entirely
on the two integer coordinates. -/
def transform (m n k : ℕ) (p : Site) : Site :=
  (plus m)^[k] ((minus m)^[n-k] p)

def countOnce (m : ℕ) (cost : List Site → ℝ) (n : ℕ) (xs : List Site) : ℝ :=
  ∑ k ∈ Finset.range (n+1), cost (xs.map (transform m n k))

private theorem emb_iterate (g : Site → Site) (a : ℂ) (hg : ∀ p, embed (g p) = a * embed p)
    (n : ℕ) (p : Site) : embed (g^[n] p) = a^n * embed p := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hg, ih, pow_succ', mul_assoc]

theorem emb_transform (m n k : ℕ) (p : Site) :
    embed (transform m n k p) = route (step m) n k * embed p := by
  rw [transform, emb_iterate _ _ (emb_plus m), emb_iterate _ _ (emb_minus m), route, mul_assoc]

theorem transform_inj {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    Set.InjOn (transform m n) (↑(Finset.range (n+1)) : Set ℕ) := by
  intro j hj k hk he
  apply route_inj hm n hj hk
  have hh := congrArg embed (congrFun he (1,0))
  simpa only [emb_transform, emb1, mul_one] using hh

theorem countOnce_eq (m : ℕ) (cost : List Site → ℝ) (n : ℕ) (xs : List Site) :
    countOnce m cost n xs = total (step m) (liftFee cost) n (xs.map embed) := by
  unfold countOnce total
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h : readSite ∘ ((route (step m) n k * ·) ∘ embed) = transform m n k := by
    funext p
    simp only [Function.comp_apply, ← emb_transform, read_emb]
  simp only [liftFee, List.map_map, h]

theorem integer_common_unit {m : ℕ} (hm : 2 ≤ m) {cost : List Site → ℝ}
    (hc : Admissible cost) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n => tree m cost n reference / (2*‖step m‖)^n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => countOnce m cost n reference / (((n:ℝ)+1)*‖step m‖^n))
        atTop (𝓝 c) := by
  simp only [tree_eq, countOnce_eq, refmap]
  exact common_unit hm hc.seed

/-- The grid result stated directly in terms of integer operations. -/
theorem integer_limit {m : ℕ} (hm : 2 ≤ m) {cost : List Site → ℝ}
    (hc : Admissible cost) :
    (∀ᶠ n in atTop, 0 < countOnce m cost n reference) ∧
    ∀ xs : List Site, Tendsto (fun n => countOnce m cost n xs / countOnce m cost n reference)
      atTop (𝓝 (hullHalfPerim (xs.map embed))) := by
  constructor
  · simp only [countOnce_eq, refmap]
    exact positive_eventually hm hc.seed
  · intro xs
    simp only [countOnce_eq, refmap]
    exact grid_limit hm hc.seed _ (by
      intro z hz
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
      exact emb_grd p)

end Distinct
end Fourth
