import Schedule
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Ring.GeomSum

/-!
# Frequency multipliers along a prescribed schedule

The squared chord between the two rotated powers measures a single step's
loss of squared modulus. We compare that loss to the scheduled energy, then
telescope the losses of the partial products. Neither argument needs a
choice of arguments of complex numbers or logarithms of possibly zero factors.
-/

open Filter Topology Fourth
open scoped ComplexConjugate
noncomputable section
namespace Fifth

/-- Difference between the two possible phase multipliers. -/
def chord (k m : ℕ) : ℂ :=
  (dir m : ℂ)^k - (↑((dir m)⁻¹) : ℂ)^k

/-- Squared chord length scaled by the square of the reuse count. -/
def scaledChord (k m : ℕ) : ℝ := ‖(m : ℂ) * chord k m‖^2

private theorem chord_ne {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) : chord k m ≠ 0 := by
  intro h
  have he : (dir m)^k = ((dir m)⁻¹)^k := by
    apply Circle.ext
    rw [Circle.coe_pow, Circle.coe_pow]
    exact sub_eq_zero.mp h
  apply no_resonance hm (step_ne m) k hk
  change (dir m)^(2*k) = 1
  rw [two_mul, pow_add, mul_eq_one_iff_eq_inv, ← inv_pow]
  exact he

private theorem scaled_pos {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) :
    0 < scaledChord k m :=
  sq_pos_of_pos (norm_pos_iff.mpr
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (chord_ne hk hm)))

/-- The normalized step tends to one, and its first chord is of order 1/m. -/
theorem first_chord :
    Tendsto (fun m => (dir m : ℂ)) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ => (m : ℂ) * chord 1 m) atTop (𝓝 (2 * Complex.I)) := by
  have ht : Tendsto (fun m : ℕ => step m / (m : ℂ)) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => (1:ℂ) / m) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h' := (h.const_mul Complex.I).const_add 1
    rw [mul_zero, add_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [step, add_div, div_self (Nat.cast_ne_zero.mpr hm.ne'), ← mul_div_assoc, mul_one]
  have hr : Tendsto (fun m : ℕ => (‖step m‖ : ℂ) / (m : ℂ)) atTop (𝓝 1) := by
    simpa only [norm_div, Complex.norm_natCast, Complex.ofReal_div, Complex.ofReal_natCast,
      norm_one, Complex.ofReal_one] using ht.norm.ofReal
  constructor
  · have h := ht.div hr one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Pi.div_apply, div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hm.ne')]
    rfl
  · have h := (hr.inv₀ one_ne_zero).const_mul (2 * Complex.I)
    rw [inv_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards with m
    rw [inv_div, chord, pow_one, pow_one, Circle.coe_inv_eq_conj]
    change _ = (m:ℂ) * (step m / (‖step m‖ : ℂ) - conj (step m / (‖step m‖ : ℂ)))
    rw [map_div₀, Complex.conj_ofReal, ← sub_div]
    simp only [step, map_add, map_natCast, Complex.conj_I]
    ring

/-- The geometric sum of k terms tends to k, giving the exact leading coefficient. -/
theorem scaled_limit (k : ℕ) :
    Tendsto (scaledChord k) atTop (𝓝 (((k:ℝ) * 2)^2)) := by
  obtain ⟨hu, h₁⟩ := first_chord
  have hv : Tendsto (fun m => (↑((dir m)⁻¹) : ℂ)) atTop (𝓝 1) := by
    simpa only [Circle.coe_inv, inv_one] using hu.inv₀ one_ne_zero
  have hs : Tendsto (fun m => ∑ i ∈ Finset.range k,
      (dir m : ℂ)^i * (↑((dir m)⁻¹) : ℂ)^(k-1-i)) atTop (𝓝 (k:ℂ)) := by
    simpa only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      using tendsto_finsetSum (Finset.range k)
        (fun i _ => (hu.pow i).mul (hv.pow (k-1-i)))
  have ht := (hs.mul h₁).norm.pow 2
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two, Complex.norm_I, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards with m
  rw [scaledChord, chord, pow_one, pow_one, mul_left_comm, geom_sum₂_mul, chord]

/-- Squared modulus lost by a single averaging step. -/
def loss (s : Plan) (k j : ℕ) : ℝ := 1 - ‖factor s k j‖^2

theorem loss_eq (s : Plan) (k j : ℕ) :
    loss s k j = s.p j * (1 - s.p j) * ‖chord k (s.m j)‖^2 := by
  have aux (p : ℝ) (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      1 - ‖(p:ℂ) * x + (1 - (p:ℂ)) * y‖^2 = p * (1 - p) * ‖x - y‖^2 := by
    have h₁ : 1 - ‖x‖^2 = 0 := by rw [hx]; norm_num
    have h₂ : 1 - ‖y‖^2 = 0 := by rw [hy]; norm_num
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im] at h₁ h₂ ⊢
    linear_combination p * h₁ + (1 - p) * h₂
  exact aux (s.p j) _ _ (by simp [norm_pow]) (by simp [norm_pow])

private theorem loss_nonneg (s : Plan) (k j : ℕ) : 0 ≤ loss s k j := by
  rw [loss_eq]
  exact mul_nonneg (mul_nonneg (s.lo j) (sub_nonneg.mpr (s.hi j))) (sq_nonneg _)

private theorem energy_nn (s : Plan) (j : ℕ) : 0 ≤ energy s j := by
  unfold energy
  split
  · exact div_nonneg (mul_nonneg (s.lo j) (sub_nonneg.mpr (s.hi j))) (sq_nonneg _)
  · exact le_rfl

theorem loss_scaled (s : Plan) (k j : ℕ) (hm : 2 ≤ s.m j) :
    loss s k j = scaledChord k (s.m j) * energy s j := by
  have hn : 0 < s.m j := by omega
  rw [loss_eq, energy, ite_eq_left hm, scaledChord, norm_mul, Complex.norm_natCast, mul_pow]
  field_simp

private theorem loss_diverges {s : Plan} (hs : Diverges s) (k : ℕ) (hk : 0 < k) :
    ¬ Summable (loss s k) := by
  intro hl
  obtain ⟨C, hC⟩ := ((scaled_limit k).inv₀ (by positivity)).bddAbove_range
  have hc : 0 ≤ C := (inv_nonneg.mpr (scaled_pos hk (show 2 ≤ 2 from le_rfl)).le).trans
    (hC (Set.mem_range_self 2))
  refine hs (Summable.of_nonneg_of_le (energy_nn s) (fun j => ?_) (hl.mul_left C))
  by_cases hm : 2 ≤ s.m j
  · rw [loss_scaled s k j hm, ← mul_assoc]
    exact le_mul_of_one_le_left (energy_nn s j)
      ((inv_le_iff_one_le_mul₀ (scaled_pos hk hm)).mp (hC (Set.mem_range_self _)))
  · rw [energy, ite_eq_right hm]
    exact mul_nonneg hc (loss_nonneg s k j)

/-- Both exceptional steps have identical fourth powers on the two branches. -/
private theorem exceptional {m : ℕ} (hm : ¬ 2 ≤ m) : chord 4 m = 0 := by
  rw [chord, Circle.coe_inv_eq_conj]
  change (step m / (‖step m‖ : ℂ))^4 - (conj (step m / (‖step m‖ : ℂ)))^4 = 0
  rw [map_div₀, Complex.conj_ofReal, div_pow, div_pow, sub_eq_zero]
  suffices step m ^ 4 = (conj (step m))^4 by rw [this]
  rcases show m = 0 ∨ m = 1 by omega with h | h <;>
    subst m <;> apply Complex.ext <;> norm_num [step, pow_succ]

private theorem fourth_loss (s : Plan) (j : ℕ) :
    loss s 4 j = scaledChord 4 (s.m j) * energy s j := by
  by_cases hm : 2 ≤ s.m j
  · exact loss_scaled s 4 j hm
  · simp [loss_eq, exceptional hm, energy, hm]

private theorem fourth_ne (s : Plan) (j : ℕ) : factor s 4 j ≠ 0 := by
  intro he
  by_cases hm : 2 ≤ s.m j
  · have ht : (dir (s.m j) : ℂ)^4 + (↑((dir (s.m j))⁻¹) : ℂ)^4 = 0 := by
      calc
        _ = factor s 4 j + conj (factor s 4 j) := by
          simp only [factor, Circle.coe_inv_eq_conj, map_add, map_mul, map_sub, map_one,
            Complex.conj_ofReal, map_pow, Complex.conj_conj]
          ring
        _ = 0 := by rw [he, map_zero, add_zero]
    apply chord_ne (k := 8) (by decide) hm
    rw [chord, show 8 = 4 * 2 by decide, pow_mul, pow_mul,
      eq_neg_of_add_eq_zero_left ht, neg_sq, sub_self]
  · have hl := loss_eq s 4 j
    simp [loss, he, exceptional hm] at hl

private theorem fourth_summable {s : Plan} (hs : Summable (energy s)) :
    Summable (loss s 4) := by
  obtain ⟨C, hC⟩ := (scaled_limit 4).bddAbove_range
  refine Summable.of_nonneg_of_le (loss_nonneg s 4) (fun j => ?_) (hs.mul_left C)
  rw [fourth_loss]
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self _)) (energy_nn s j)

private def power (s : Plan) (k n : ℕ) : ℝ := ‖coeff s k n‖^2

private theorem power_nn (s : Plan) (k n : ℕ) : 0 ≤ power s k n := sq_nonneg _

private theorem drop_eq (s : Plan) (k n : ℕ) :
    power s k n - power s k (n+1) = power s k n * loss s k n := by
  unfold power coeff loss
  rw [Finset.prod_range_succ, norm_mul, mul_pow, mul_one_sub]

/-- Compare the total loss on an interval with both endpoint powers. -/
private theorem interval_bound (s : Plan) (k : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    power s k m * (∑ j ∈ Finset.Ico n m, loss s k j) ≤ power s k n - power s k m ∧
    power s k n - power s k m ≤ power s k n * (∑ j ∈ Finset.Ico n m, loss s k j) := by
  have ha : Antitone (power s k) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [← sub_nonneg, drop_eq]
    exact mul_nonneg (power_nn s k j) (loss_nonneg s k j)
  have he : power s k n - power s k m =
      ∑ j ∈ Finset.Ico n m, power s k j * loss s k j := by
    rw [Finset.sum_Ico_eq_sub _ hnm]
    simp_rw [← drop_eq, Finset.sum_range_sub']
    ring
  rw [he, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (ha (Finset.mem_Ico.mp hj).2.le) (loss_nonneg s k j)
  · exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (ha (Finset.mem_Ico.mp hj).1) (loss_nonneg s k j)

/-- Divergent scheduled energy extinguishes every positive frequency. -/
theorem spectral {s : Plan} (hs : Diverges s) (k : ℕ) (hk : 0 < k) : Dies s k := by
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (loss_nonneg s k)).mp
    (loss_diverges hs k hk)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(ht.const_mul_atTop (sq_pos_of_pos hε)).eventually_gt_atTop 1] with n hn
  rw [dist_zero_right]
  have hb := (interval_bound s k (Nat.zero_le n)).1
  rw [Finset.sum_Ico_eq_sub _ (Nat.zero_le n), Finset.range_zero, Finset.sum_empty,
    sub_zero, show power s k 0 = 1 by simp [power, coeff]] at hb
  by_contra! he
  have hle : ε^2 ≤ power s k n := (sq_le_sq₀ hε.le (norm_nonneg _)).mpr he
  have h := hn.trans_le (mul_le_mul_of_nonneg_right hle
    (Finset.sum_nonneg fun j _ => loss_nonneg s k j))
  linarith [power_nn s k n]

/-- A surviving finite prefix is essential here. The fourth frequency always
has such a prefix, including when an exceptional step was used. -/
theorem converse {s : Plan} (h : Dies s 4) : Diverges s := by
  intro hs
  have hsum := (fourth_summable hs).hasSum.tendsto_sum_nat
  obtain ⟨n, hn⟩ := (hsum.eventually_const_lt (sub_lt_self _ zero_lt_one)).exists
  have hp : 0 < power s 4 n := sq_pos_of_pos (norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr (fun j _ => fourth_ne s j)))
  have ht : Tendsto (power s 4) atTop (𝓝 0) := by
    unfold Dies at h
    change Tendsto (fun m => ‖coeff s 4 m‖^2) atTop (𝓝 0)
    simpa using h.norm.pow 2
  have hb : power s 4 n - 0 ≤ power s 4 n *
      ((∑' j, loss s 4 j) - ∑ j ∈ Finset.range n, loss s 4 j) := by
    apply le_of_tendsto_of_tendsto (ht.const_sub _) ((hsum.sub_const _).const_mul _)
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa only [Finset.sum_Ico_eq_sub _ hm] using (interval_bound s 4 hm).2
  have hc := mul_lt_mul_of_pos_left
    (show (∑' j, loss s 4 j) - (∑ j ∈ Finset.range n, loss s 4 j) < 1 by linarith) hp
  linarith

end Fifth
