import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric two-point averages on the circle

The proof uses a finite covering by even powers and the common modulus of
continuity of all iterates. No assumption on the existence of a limit or
on its rotational invariance enters the proof.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace Mixing

/-- The mean of the two translates, iterated `n` times. -/
def avg (u : Circle) (f : Circle → ℝ) : ℕ → Circle → ℝ
  | 0, z => f z
  | n + 1, z => (avg u f n (z * u) + avg u f n (z * u⁻¹)) / 2

/-- Aperiodicity of the squared step gives a dense forward orbit. -/
theorem dense_even_powers (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1) :
    DenseRange (fun k : ℕ => (u ^ 2) ^ k) := by
  have hs : Function.Surjective (@AddCircle.toCircle 1) := by
    intro y
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective y
    exact ⟨x, by rwa [AddCircle.homeomorphCircle_apply] at hx⟩
  obtain ⟨x, hx⟩ := hs (u ^ 2)
  have ho : addOrderOf x = 0 := by
    by_contra h
    apply hu (addOrderOf x) (Nat.pos_of_ne_zero h)
    rw [pow_mul, ← hx, ← AddCircle.toCircle_nsmul, addOrderOf_nsmul_eq_zero,
      AddCircle.toCircle_zero]
  apply denseRange_zpow_iff_pow.mp
  have hd := hs.denseRange.comp (AddCircle.denseRange_zsmul_iff.mpr ho)
    AddCircle.continuous_toCircle
  simpa only [Function.comp_def, AddCircle.toCircle_zsmul, hx] using hd

/-- A single finite number of steps works for all starting and target points. -/
private theorem even_net (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ x : Circle, ∃ k ≤ K, dist x ((u ^ 2) ^ k) < δ := by
  let U (k : ℕ) := Metric.ball ((u ^ 2) ^ k) δ
  have hc : (univ : Set Circle) ⊆ ⋃ k, U k := by
    intro x _
    obtain ⟨k, hk⟩ := (dense_even_powers u hu).exists_dist_lt x hδ
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hc
  refine ⟨s.sup id, fun x => ?_⟩
  obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨k, Finset.le_sup (f := id) hk, h⟩

private theorem rot_dist (x y v : Circle) : dist (x * v) (y * v) = dist x y := by
  change dist ((x : ℂ) * v) ((y : ℂ) * v) = dist (x : ℂ) (y : ℂ)
  simp only [dist_eq_norm, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]

private theorem common_modulus (u : Circle) (f : Circle → ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (x y : Circle), dist x y < δ →
      avg u f n x - avg u f n y < ε := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  refine ⟨δ, hδ, fun n => ?_⟩
  induction n with
  | zero =>
    intro x y hxy
    have hd := h hxy
    rw [Real.dist_eq] at hd
    exact (le_abs_self _).trans_lt hd
  | succ n ih =>
    intro x y hxy
    have h₁ := ih (x*u) (y*u) (by rwa [rot_dist])
    have h₂ := ih (x*u⁻¹) (y*u⁻¹) (by rwa [rot_dist])
    rw [avg, avg]
    linarith

private theorem preserve_lower (u : Circle) (f : Circle → ℝ) {a : ℝ} {n m : ℕ}
    (ha : ∀ z, a ≤ avg u f n z) (hm : n ≤ m) : ∀ z, a ≤ avg u f m z := by
  induction m, hm using Nat.le_induction with
  | base => exact ha
  | succ m _ ih =>
    intro z
    rw [avg]
    linarith [ih (z*u), ih (z*u⁻¹)]

/-- The path with `k` positive and `K-k` negative steps contributes at least
its own excess over the lower bound times `2⁻ᴷ` to the average. -/
private theorem path_bound (u : Circle) (f : Circle → ℝ) {a : ℝ} {n : ℕ}
    (ha : ∀ z, a ≤ avg u f n z) (K k : ℕ) (hk : k ≤ K) (z : Circle) :
    avg u f n (z * (u⁻¹)^K * (u^2)^k) - a ≤
      (2 : ℝ)^K * (avg u f (n+K) z - a) := by
  induction K generalizing k z with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [this]
  | succ K ih =>
    have hb := preserve_lower u f ha (Nat.le_add_right n K)
    rw [Nat.add_succ n K, avg, pow_succ (2 : ℝ) K]
    cases k with
    | zero =>
      rw [pow_succ' (u⁻¹), ← mul_assoc]
      refine (ih 0 (Nat.zero_le K) (z*u⁻¹)).trans ?_
      rw [mul_assoc ((2 : ℝ)^K)]
      exact mul_le_mul_of_nonneg_left (by linarith [hb (z*u)]) (by positivity)
    | succ k =>
      have he : z * (u⁻¹)^(K+1) * (u^2)^(k+1) = z*u * (u⁻¹)^K * (u^2)^k := by
        rw [pow_succ' (u⁻¹), pow_succ' (u^2), pow_two]
        calc
          _ = z * (u⁻¹ * u) * u * (u⁻¹)^K * (u * u)^k := by ac_rfl
          _ = _ := by rw [inv_mul_cancel, mul_one]
      rw [he]
      refine (ih k (Nat.le_of_succ_le_succ hk) (z*u)).trans ?_
      rw [mul_assoc ((2 : ℝ)^K)]
      exact mul_le_mul_of_nonneg_left (by linarith [hb (z*u⁻¹)]) (by positivity)

private def lowers (u : Circle) (f : Circle → ℝ) : Set ℝ :=
  {a | ∃ n : ℕ, ∀ z, a ≤ avg u f n z}

private theorem lowers_bdd (u : Circle) (f : Circle → ℝ) (hf : Continuous f) :
    BddAbove (lowers u f) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  have hupper (n : ℕ) : ∀ z, avg u f n z ≤ M := by
    induction n with
    | zero => exact fun z => hM (mem_range_self z)
    | succ n ih =>
      intro z
      rw [avg]
      linarith [ih (z*u), ih (z*u⁻¹)]
  refine ⟨M, ?_⟩
  rintro a ⟨n, ha⟩
  exact (ha 1).trans (hupper n 1)

/-- Uniform lower improvement from one large value anywhere on the circle. -/
private theorem improve (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    (f : Circle → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (n : ℕ) (a : ℝ), (∀ z, a ≤ avg u f n z) → ∀ y,
      a + (avg u f n y - a - ε) / (2 : ℝ)^K ∈ lowers u f := by
  obtain ⟨δ, hδ, hd⟩ := common_modulus u f hf hε
  obtain ⟨K, hK⟩ := even_net u hu hδ
  refine ⟨K, fun n a ha y => ⟨n+K, fun z => ?_⟩⟩
  let v := z * (u⁻¹)^K
  obtain ⟨k, hk, hdist⟩ := hK (y * v⁻¹)
  have hclose : dist y (v * (u^2)^k) < δ := by
    rw [mul_comm v, ← inv_mul_cancel_right y v, rot_dist]
    exact hdist
  have h₁ := hd n y _ hclose
  have h₂ := path_bound u f ha K k hk z
  change avg u f n (v * (u^2)^k) - a ≤ _ at h₂
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : (0 : ℝ) < 2^K), mul_comm]
  linarith

/-- All starting directions converge uniformly to the same positive constant. -/
theorem mix_uniform (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    (f : Circle → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hp : ∃ z, 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Circle, |avg u f n z - c| < ε := by
  let c := sSup (lowers u f)
  have hb := lowers_bdd u f hf
  have hc : ∀ a ∈ lowers u f, a ≤ c := fun _ ha => le_csSup hb ha
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hp
    obtain ⟨K, hK⟩ := improve u hu f hf (half_pos hy)
    have h := hc _ (hK 0 0 hn y)
    rw [avg] at h
    exact lt_of_lt_of_le (by
      rw [zero_add]
      exact div_pos (by linarith) (by positivity)) h
  · intro ε hε
    obtain ⟨K, hK⟩ := improve u hu f hf (half_pos hε)
    have hpow : (0 : ℝ) < 2^K := by positivity
    have hnear : c - (ε/2) / 2^K < c := sub_lt_self _ (div_pos (half_pos hε) hpow)
    obtain ⟨a, ⟨N, ha⟩, hca⟩ := exists_lt_of_lt_csSup
      (show (lowers u f).Nonempty from ⟨0, 0, hn⟩) hnear
    have hac := hc a ⟨N, ha⟩
    have hgap : (c-a) * 2^K < ε/2 := (lt_div_iff₀ hpow).mp (by linarith)
    have hsmall : c-a ≤ (c-a) * 2^K :=
      le_mul_of_one_le_right (sub_nonneg.mpr hac) (one_le_pow₀ (by norm_num))
    refine ⟨N, fun n hn' z => abs_lt.mpr ⟨?_, ?_⟩⟩
    · linarith [preserve_lower u f ha hn' z]
    · have h := hc _ (hK n a (preserve_lower u f ha hn') z)
      have hh : avg u f n z - a - ε/2 ≤ (c-a) * 2^K :=
        (div_le_iff₀ hpow).mp (by linarith)
      linarith

/-- Pointwise form of `mix_uniform` for composing with other limits. -/
theorem mix (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    (f : Circle → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hp : ∃ z, 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Circle, Tendsto (fun n => avg u f n z) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := mix_uniform u hu f hf hn hp
  refine ⟨c, hc, fun z => Metric.tendsto_atTop.mpr (fun ε hε => ?_)⟩
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn' => by rw [Real.dist_eq]; exact hN n hn' z⟩

/-- Average over one copy of each possible endpoint after n steps. -/
def distinctAvg (u : Circle) (f : Circle → ℝ) (n : ℕ) (z : Circle) : ℝ :=
  (∑ k ∈ Finset.range (n+1), f (z * (u⁻¹)^n * (u^2)^k)) / ((n : ℝ) + 1)

theorem distinct_endpoints (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    (n : ℕ) (z : Circle) : Function.Injective (fun k : ℕ => z * (u⁻¹)^n * (u^2)^k) := by
  have aux {j k : ℕ} (hlt : j < k) (he : (u^2)^j = (u^2)^k) : False := by
    apply hu (k-j) (Nat.sub_pos_of_lt hlt)
    rw [pow_mul, pow_sub _ hlt.le, he, mul_inv_cancel]
  intro j k he
  have h := mul_left_cancel he
  exact le_antisymm (le_of_not_gt fun ht => aux ht h.symm) (le_of_not_gt fun ht => aux ht h)

private def orbitSum (u : Circle) (f : Circle → ℝ) (n m : ℕ) (z : Circle) : ℝ :=
  ∑ k ∈ Finset.range (n+1), avg u f m (z * u^m * (u^2)^k)

/-- Applying a single symmetric average to an orbit sum translates one of
the two copies by one index. Only the endpoints survive subtraction. -/
private theorem orbitSum_step (u : Circle) (f : Circle → ℝ) (n m : ℕ) (z : Circle) :
    orbitSum u f n (m+1) z - orbitSum u f n m z =
      (avg u f m (z * u^m * (u^2)^(n+1)) - avg u f m (z * u^m)) / 2 := by
  let g (k : ℕ) := avg u f m (z * u^m * (u^2)^k)
  have hs (k : ℕ) : avg u f (m+1) (z * u^(m+1) * (u^2)^k) - g k =
      (g (k+1) - g k) / 2 := by
    have h₁ : z * u^(m+1) * (u^2)^k * u = z * u^m * (u^2)^(k+1) := by
      rw [pow_succ u, pow_succ (u^2), pow_two]
      ac_rfl
    have h₂ : z * u^(m+1) * (u^2)^k * u⁻¹ = z * u^m * (u^2)^k := by
      rw [pow_succ u, ← mul_assoc z, mul_right_comm (z*u^m) u, mul_inv_cancel_right]
    rw [avg, h₁, h₂]
    unfold g
    ring
  change (∑ k ∈ Finset.range (n+1), avg u f (m+1) (z * u^(m+1) * (u^2)^k)) -
    (∑ k ∈ Finset.range (n+1), g k) = _
  rw [← Finset.sum_sub_distrib]
  simp_rw [hs]
  rw [← Finset.sum_div, Finset.sum_range_sub]
  simp [g]

private theorem orbitSum_bound (u : Circle) (f : Circle → ℝ) (hn : ∀ z, 0 ≤ f z)
    {M : ℝ} (hM : ∀ z, f z ≤ M) (n m : ℕ) (z : Circle) :
    |orbitSum u f n m z - orbitSum u f n 0 z| ≤ m * M := by
  have hbound (j : ℕ) : ∀ y, 0 ≤ avg u f j y ∧ avg u f j y ≤ M := by
    induction j with
    | zero => exact fun y => ⟨hn y, hM y⟩
    | succ j ih =>
      intro y
      rw [avg]
      constructor <;> linarith [ih (y*u), ih (y*u⁻¹)]
  induction m with
  | zero => simp
  | succ m ih =>
    have hdiff : |orbitSum u f n (m+1) z - orbitSum u f n m z| ≤ M := by
      rw [orbitSum_step, abs_le]
      constructor <;> linarith [hbound m (z * u^m * (u^2)^(n+1)), hbound m (z * u^m)]
    refine (abs_sub_le _ (orbitSum u f n m z) _).trans ?_
    push_cast
    linarith

theorem distinct_limit (u : Circle) (f : Circle → ℝ) (hf : Continuous f)
    (hn : ∀ z, 0 ≤ f z) {c : ℝ}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Circle, |avg u f n z - c| < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Circle, |distinctAvg u f n z - c| < ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  obtain ⟨m, hm⟩ := h (ε/2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) * M / (ε/2))
  refine ⟨N, fun n hn' z => ?_⟩
  let y := z * (u⁻¹)^n
  have hb : (m : ℝ) * M < ((n : ℝ)+1) * (ε/2) := by
    apply (div_lt_iff₀ (half_pos hε)).mp
    exact hN.trans ((Nat.cast_le.mpr hn').trans_lt (lt_add_one _))
  have hs : |orbitSum u f n m y - ((n : ℝ)+1) * c| ≤ ((n : ℝ)+1) * (ε/2) := by
    have ht := Finset.abs_sum_le_sum_abs
      (fun k => avg u f m (y * u^m * (u^2)^k) - c) (Finset.range (n+1))
    have he := ht.trans (Finset.sum_le_sum (g := fun _ => ε/2)
      (fun k _ => (hm m le_rfl (y * u^m * (u^2)^k)).le))
    simpa [orbitSum, Finset.sum_sub_distrib] using he
  have hd := orbitSum_bound u f hn (M := M) (fun t => hM (mem_range_self t)) n m y
  have he : distinctAvg u f n z = orbitSum u f n 0 y / ((n : ℝ)+1) := by
    simp [distinctAvg, orbitSum, avg, y]
  have hp : (0 : ℝ) < n+1 := by positivity
  rw [he, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [abs_lt]
  rw [abs_le] at hd hs
  constructor <;> linarith

/-- The two counting rules give the same asymptotic mean, even if the
initial direction is allowed to vary with the number of iterations. -/
theorem mix_both (u : Circle) (hu : ∀ k : ℕ, 0 < k → u ^ (2*k) ≠ 1)
    (f : Circle → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hp : ∃ z, 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ → Circle,
      Tendsto (fun n => avg u f n (z n)) atTop (𝓝 c) ∧
      Tendsto (fun n => distinctAvg u f n (z n)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := mix_uniform u hu f hf hn hp
  have hd := distinct_limit u f hf hn h
  refine ⟨c, hc, fun z => ⟨Metric.tendsto_atTop.mpr ?_, Metric.tendsto_atTop.mpr ?_⟩⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn' => by rw [Real.dist_eq]; exact hN n hn' (z n)⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hd ε hε
    exact ⟨N, fun n hn' => by rw [Real.dist_eq]; exact hN n hn' (z n)⟩

end Mixing
