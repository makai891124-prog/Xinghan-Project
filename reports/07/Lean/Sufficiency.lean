import Bridge

open scoped ComplexConjugate
open Filter Topology Fourth
noncomputable section
namespace Fifth

variable {d : List ℂ → ℝ} {f : Circle → ℝ} {s : Plan}

theorem radial_estimate {ε R : ℝ}
    (approx : ∀ (x y : ℂ) (r : ℝ) (w : Circle), R ≤ r → x - y = (r : ℂ) * (w : ℂ) →
      |d [x,y] / r - f w| ≤ ε)
    (n : ℕ) (x y : ℂ) (r : ℝ) (w : Circle)
    (hR : R ≤ expansion s n * r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    |lifted s d n [x,y] / (expansion s n * r) - avg s f n w| ≤ ε := by
  induction n generalizing x y r w with
  | zero => simpa [expansion,lifted,avg] using approx x y r w (by simpa [expansion] using hR) hw
  | succ n ih =>
    rw [expansion, mul_assoc] at hR
    have left := ih _ _ _ _ hR (mapped_pos (s.m n) x y r w hw)
    have right := ih _ _ _ _ hR (mapped_neg (s.m n) x y r w hw)
    simp only [lifted,List.map_cons,List.map_nil,avg,expansion]
    rw [mul_assoc (expansion s n), add_div, mul_div_assoc, mul_div_assoc]
    exact mixture_bound (s.lo n) (s.hi n) left right

theorem radial_error
    (approx : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (x y : ℂ) (r : ℝ) (w : Circle),
      R ≤ r → x - y = (r : ℂ) * (w : ℂ) → |d [x,y] / r - f w| ≤ ε)
    (hs : Diverges s)
    (x y : ℂ) (r : ℝ) (w : Circle) (hr : 0 < r) (hw : x-y = (r:ℂ)*(w:ℂ)) :
    Tendsto (fun n => lifted s d n [x,y] / (expansion s n*r) - avg s f n w)
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := approx _ (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((expands hs).eventually (eventually_ge_atTop (R/r)))
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (radial_estimate hR n x y r w
    ((div_le_iff₀ hr).mp (hN n hn)) hw) (half_lt_self hε)

def Mixes (s : Plan) : Prop :=
  ∀ f : Circle → ℝ, Continuous f → (∀ z, 0 ≤ f z) → (∃ z, 0 < f z) →
    ∃ c : ℝ, 0 < c ∧ ∀ z : Circle, Tendsto (fun n => avg s f n z) atTop (𝓝 c)

theorem scaled (hs : Diverges s) (mix : Mixes s) (hd : Seed d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : ℂ,
      Tendsto (fun n => lifted s (rounded d) n [x,y] / expansion s n)
        atTop (𝓝 (c * dist x y)) := by
  obtain ⟨f,hf,hn,hp,approx⟩ := hd.profile
  obtain ⟨c,hc,lim⟩ := mix f hf hn hp
  refine ⟨c, hc, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    have hh : IsFee (rounded d) := hd.fee.pull snap
    simp only [fun n => (lifted_fee s hh n).diag x, zero_div, dist_self, mul_zero]
    exact tendsto_const_nhds
  have hnz := sub_ne_zero.mpr hxy
  have hr := norm_pos_iff.mpr hnz
  have hlim := radial_error approx hs x y ‖x-y‖
    (unitDir (x-y) hnz) hr (polar _ hnz).symm
  have hh := (hlim.add (lim (unitDir (x-y) hnz))).mul_const ‖x-y‖
  simp only [sub_add_cancel, zero_add, ← div_div, div_mul_cancel₀ _ hr.ne'] at hh
  rw [dist_eq_norm]
  exact hh

theorem suffices_all (hs : Diverges s) (mix : Mixes s) : Universal s := by
  intro D hd
  let g := rounded (liftFee D)
  obtain ⟨c,hc,h⟩ := scaled hs mix hd.seed
  have h1 : Tendsto (fun n => lifted s g n [1,0] / expansion s n) atTop (𝓝 c) := by
    simpa only [dist_zero_right,norm_one,mul_one] using h 1 0
  have hg : IsFee g := hd.seed.fee.pull snap
  let F := fun (n : ℕ) (l : List ℂ) => lifted s g n l / lifted s g n [1,0]
  have hf (n : ℕ) : IsFee (F n) := by
    unfold F
    simp_rw [div_eq_inv_mul]
    have hm := lifted_fee s hg n
    exact .scale _ (inv_nonneg.mpr (hm.nn [1,0])) hm
  have hd' (x y : ℂ) : Tendsto (fun n => F n [x,y]) atTop (𝓝 (dist x y)) := by
    have ht := (h x y).div h1 hc.ne'
    rw [mul_div_cancel_left₀ _ hc.ne'] at ht
    apply ht.congr'
    filter_upwards with n
    exact div_div_div_cancel_right₀ (expansion_pos s n).ne' _ _
  constructor
  · simp only [bill_eq,refmap]
    filter_upwards [h1.eventually (lt_mem_nhds hc)] with n hn
    have hh : 0 < lifted s g n [1,0] / expansion s n := hn
    simpa only [zero_mul] using (lt_div_iff₀ (expansion_pos s n)).mp hh
  · intro xs
    simp only [bill_eq,refmap]
    exact tendsto_hull_all hf hd' (xs.map embed)

end Fifth
