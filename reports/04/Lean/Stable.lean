import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Uniform radial limits of subadditive functions

The upper bound controls changes of both radius and direction. The limit
exists before imposing any rotational symmetry on the generating rule.
-/

open Filter
open scoped Topology NNReal

namespace Stable

/-- Extend a subadditive cost from an additive subgroup without changing
any of its original values. The extension is used only for estimates. -/
theorem extend (P : ℂ → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (sub : ∀ x y, P x → P y → P (x - y))
    (h : ℂ → ℝ) (nonneg : ∀ x, P x → 0 ≤ h x)
    (tri : ∀ x y, P x → P y → h (x + y) ≤ h x + h y)
    {C : ℝ} (hC : 0 < C) (bound : ∀ x, P x → h x ≤ C * ‖x‖) :
    ∃ g : ℂ → ℝ, (∀ x, P x → g x = h x) ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, g (x + y) ≤ g x + g y) ∧ (∀ x, g x ≤ C * ‖x‖) := by
  let : Nonempty (Subtype P) := ⟨⟨0, zero⟩⟩
  let cost (x : ℂ) (v : Subtype P) := h v + C * ‖x - v.val‖
  have nn (x : ℂ) (v : Subtype P) : 0 ≤ cost x v :=
    add_nonneg (nonneg _ v.property) (mul_nonneg hC.le (norm_nonneg _))
  have below (x : ℂ) : BddBelow (Set.range (cost x)) :=
    ⟨0, Set.forall_mem_range.mpr (nn x)⟩
  refine ⟨fun x => ⨅ v, cost x v, ?_, fun x => le_ciInf (nn x), ?_, ?_⟩
  · intro x hx
    refine le_antisymm (ciInf_le_of_le (below x) ⟨x, hx⟩ (by simp [cost])) ?_
    refine le_ciInf fun v => ?_
    have hsub := sub x v hx v.property
    have hstep := tri v (x - v.val) v.property hsub
    rw [add_sub_cancel] at hstep
    exact hstep.trans (add_le_add_right (bound _ hsub) _)
  · intro x y
    refine le_ciInf_add_ciInf fun v w => ciInf_le_of_le (below (x + y))
      ⟨v + w.val, add _ _ v.property w.property⟩ ?_
    change h (v.val + w.val) + C * ‖x + y - (v.val + w.val)‖ ≤
      h v + C * ‖x - v.val‖ + (h w + C * ‖y - w.val‖)
    rw [add_sub_add_comm, add_add_add_comm (h v), ← mul_add]
    exact add_le_add (tri _ _ v.property w.property)
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) hC.le)
  · intro x
    have h0 := le_antisymm (show h 0 ≤ 0 by simpa using bound 0 zero) (nonneg 0 zero)
    exact ciInf_le_of_le (below x) ⟨0, zero⟩ (by simp [cost, h0])

theorem variation (h : ℂ → ℝ) (tri : ∀ x y, h (x + y) ≤ h x + h y)
    {C : ℝ} (bound : ∀ x, h x ≤ C * ‖x‖) (x y : ℂ) :
    |h x - h y| ≤ C * ‖x - y‖ := by
  have upper (u v : ℂ) : h u - h v ≤ C * ‖u - v‖ := by
    refine le_trans ?_ (bound (u - v))
    rw [sub_le_iff_le_add]
    simpa only [sub_add_cancel] using tri (u - v) v
  exact abs_sub_le_iff.mpr ⟨upper x y, by rw [norm_sub_rev]; exact upper y x⟩

/-- Fekete on a ray, followed by interpolation between consecutive integers. -/
private lemma ray (h : ℂ → ℝ) (nonneg : ∀ x, 0 ≤ h x)
    (tri : ∀ x y, h (x + y) ≤ h x + h y) {C : ℝ} (hC : 0 < C)
    (diff : ∀ x y, |h x - h y| ≤ C * ‖x - y‖) (z : Circle) :
    ∃ l : ℝ, Tendsto (fun r : ℝ => h (r • (z : ℂ)) / r) atTop (𝓝 l) := by
  have sub : Subadditive (fun n : ℕ => h (n • (z : ℂ))) := by
    intro m n
    simpa only [add_smul] using tri (m • (z : ℂ)) (n • (z : ℂ))
  have hn := sub.tendsto_lim (by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (nonneg _) (Nat.cast_nonneg n))
  have hfloor : Tendsto (fun r : ℝ => h (⌊r⌋₊ • (z : ℂ)) / r) atTop (𝓝 sub.lim) := by
    have ht := (hn.comp (tendsto_nat_floor_atTop (α := ℝ))).mul tendsto_nat_floor_div_atTop
    rw [mul_one] at ht
    refine ht.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun r hr => ?_)
    exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hr).ne')
  refine ⟨sub.lim, hfloor.congr_dist ?_⟩
  have hsmall : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsmall
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr]
  refine div_le_div_of_nonneg_right ?_ hr.le
  refine (diff _ _).trans ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul, norm_smul, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hr.le))]
  exact mul_le_of_le_one_right hC.le (by linarith [Nat.lt_floor_add_one r])

/-- The angular Lipschitz constant is independent of the radius. -/
private lemma angular (h : ℂ → ℝ) {C : ℝ} (hC : 0 < C)
    (diff : ∀ x y, |h x - h y| ≤ C * ‖x - y‖) :
    Equicontinuous (fun (r : ℝ) (z : Circle) => h (r • (z : ℂ)) / r) := by
  apply UniformEquicontinuous.equicontinuous
  apply LipschitzWith.uniformEquicontinuous _ ⟨C, hC.le⟩
  intro r
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (h (r • (z : ℂ)) / r) (h (r • (w : ℂ)) / r) ≤ C * dist (z : ℂ) (w : ℂ)
  by_cases hr : r = 0
  · simpa [hr] using mul_nonneg hC.le (dist_nonneg (x := (z : ℂ)) (y := (w : ℂ)))
  rw [Real.dist_eq, ← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr hr), dist_eq_norm]
  refine (diff _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_left_comm, mul_comm |r|]

/-- A linear lower bound on a single ray prevents a zero limit. -/
private lemma positive (h : ℂ → ℝ) {C : ℝ} (bound : ∀ x, h x ≤ C * ‖x‖)
    (pos : ∃ v : ℂ, ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, (n : ℝ) * a ≤ h (n • v))
    (f : Circle → ℝ)
    (hf : ∀ z : Circle, Tendsto (fun r : ℝ => h (r • (z : ℂ)) / r) atTop (𝓝 (f z))) :
    ∃ z, 0 < f z := by
  obtain ⟨v, a, ha, hv⟩ := pos
  have hv' : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hh := (hv 1).trans (bound _)
    simp [he] at hh
    exact ha.not_ge hh
  let z : Circle := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv'), inv_mul_cancel₀ hv'.ne'])⟩
  have hz : ‖v‖ • (z : ℂ) = v := smul_inv_smul₀ hv'.ne' v
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * ‖v‖) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hv'
  refine ⟨z, (div_pos ha hv').trans_le (ge_of_tendsto ((hf z).comp ht) ?_)⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change a / ‖v‖ ≤ h (((n : ℝ) * ‖v‖) • (z : ℂ)) / ((n : ℝ) * ‖v‖)
  rw [mul_smul, hz, Nat.cast_smul_eq_nsmul, le_div_iff₀ (by positivity), mul_left_comm,
    div_mul_cancel₀ _ hv'.ne']
  exact hv n

/-- Every nonnegative subadditive function with a linear upper bound and
linear growth along some ray admits a continuous, nonzero radial limit,
uniformly over the unit circle. -/
theorem stable (h : ℂ → ℝ) (nonneg : ∀ x, 0 ≤ h x)
    (tri : ∀ x y, h (x + y) ≤ h x + h y)
    (bd : ∃ C : ℝ, 0 < C ∧ ∀ x, h x ≤ C * ‖x‖)
    (pos : ∃ v : ℂ, ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, (n : ℝ) * a ≤ h (n • v)) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ (∃ z, 0 < f z) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → ∀ z : Circle,
        |h (r • (z : ℂ)) / r - f z| ≤ ε := by
  obtain ⟨C, hC, bound⟩ := bd
  have diff := variation h tri bound
  choose f hf using ray h nonneg tri hC diff
  let F (r : ℝ) (z : Circle) := h (r • (z : ℂ)) / r
  have hp : Tendsto F atTop (𝓝 f) := tendsto_pi_nhds.mpr hf
  have he : Equicontinuous F := angular h hC diff
  refine ⟨f, hp.continuous_of_equicontinuous he, ?_, positive h bound pos f hf, ?_⟩
  · intro z
    apply ge_of_tendsto (hf z)
    exact (eventually_ge_atTop (0 : ℝ)).mono fun r hr => div_nonneg (nonneg _) hr
  · have hu : TendstoUniformly F f atTop :=
      UniformFun.tendsto_iff_tendstoUniformly.mp ((he.tendsto_uniformFun_iff_pi atTop f).mpr hp)
    intro ε hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hu ε hε)
    refine ⟨R, fun r hr z => ?_⟩
    simpa only [F, dist_comm (f z), Real.dist_eq] using (hR r hr z).le

end Stable
