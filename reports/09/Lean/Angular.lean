import Schedule
import Mean
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Angular mixing for a deterministic schedule

The character calculation is exact at every finite time, including at weights
zero and one. Uniform approximation by the span of the characters then gives
uniform convergence to the normalized Haar integral for every continuous profile.
-/

open Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Fifth

/-- An average with nonnegative weights of sum one is a contraction in sup norm. -/
theorem avg_contract (s : Plan) {f g : Circle → ℝ} {δ : ℝ}
    (h : ∀ z, |f z - g z| ≤ δ) (n : ℕ) (z : Circle) :
    |avg s f n z - avg s g n z| ≤ δ := by
  induction n generalizing z with
  | zero => exact h z
  | succ n ih =>
    let u := dir (s.m n)
    have hb (x y : ℝ) (hx : |x| ≤ δ) (hy : |y| ≤ δ) :
        |s.p n * x + (1 - s.p n) * y| ≤ δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (s.lo n), abs_of_nonneg (sub_nonneg.mpr (s.hi n))]
      calc
        _ ≤ s.p n * δ + (1 - s.p n) * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hx (s.lo n))
            (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (s.hi n)))
        _ = δ := by ring
    rw [avg, avg, add_sub_add_comm, ← mul_sub, ← mul_sub]
    exact hb _ _ (ih (z*u)) (ih (z*u⁻¹))

private theorem avg_plus (s : Plan) (f g : Circle → ℝ) (n : ℕ) (z : Circle) :
    avg s (fun y => f y + g y) n z = avg s f n z + avg s g n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [avg, ih, ih, avg, avg]
    ring

private theorem avg_scalar (s : Plan) (c : ℝ) (n : ℕ) (z : Circle) :
    avg s (fun _ => c) n z = c := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [avg, ih, ih]; ring

/-- Real parts of arbitrary complex scalar multiples cover both sine and cosine. -/
theorem avg_mode (s : Plan) (k : ℕ) (a : ℂ) (n : ℕ) (z : Circle) :
    avg s (fun y => (a * (y : ℂ)^k).re) n z =
      (a * (z : ℂ)^k * coeff s k n).re := by
  induction n generalizing z with
  | zero => simp [avg, coeff]
  | succ n ih =>
    rw [avg, ih, ih, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, ← Complex.add_re]
    congr 1
    simp only [Circle.coe_mul, mul_pow, Complex.ofReal_sub, Complex.ofReal_one,
      coeff, Finset.prod_range_succ, factor]
    ring

/-- Rotation through half a period reverses the sign of a nonconstant mode. -/
private theorem mode_mean_zero {k : ℕ} (hk : 0 < k) (a : ℂ) :
    (∫ z : Circle, (a * (z : ℂ)^k).re ∂Mixing.circleProb) = 0 := by
  have hw : ∃ w : Circle, (w : ℂ)^k = -1 := by
    have h := fourier_add_half_inv_index (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
      zero_lt_one (0 : AddCircle (1 : ℝ))
    rw [zero_add, fourier_eval_zero, fourier_apply, AddCircle.toCircle_zsmul, zpow_natCast,
      Circle.coe_pow] at h
    exact ⟨_, h⟩
  obtain ⟨w, hw⟩ := hw
  have h := integral_mul_left_eq_self (μ := Mixing.circleProb)
    (fun z : Circle => (a * (z : ℂ)^k).re) w
  simp only [Circle.coe_mul, mul_pow, hw, neg_one_mul, mul_neg, Complex.neg_re, integral_neg] at h
  linarith

private def UniformMean (s : Plan) (f : Circle → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Circle,
    |avg s f n z - ∫ y, f y ∂Mixing.circleProb| < ε

private theorem scalar_mean (s : Plan) (c : ℝ) : UniformMean s (fun _ => c) := by
  intro ε hε
  refine ⟨0, fun n _ z => ?_⟩
  simpa only [avg_scalar, integral_const, probReal_univ, smul_eq_mul, one_mul,
    sub_self, abs_zero] using hε

private theorem mode_mean {s : Plan} (hs : ∀ k : ℕ, 0 < k → Dies s k)
    (k : ℕ) (a : ℂ) : UniformMean s (fun z => (a * (z : ℂ)^k).re) := by
  by_cases hk : k = 0
  · simpa only [hk, pow_zero, mul_one] using scalar_mean s a.re
  have hp := Nat.pos_of_ne_zero hk
  have ht : Tendsto (fun n => ‖a‖ * ‖coeff s k n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using (hs k hp).norm.const_mul ‖a‖
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn z => ?_⟩
  rw [mode_mean_zero hp, sub_zero, avg_mode]
  refine (Complex.abs_re_le_norm _).trans_lt ?_
  rw [norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  exact hN n hn


private theorem uniform_add {s : Plan} {f g : Circle → ℝ}
    (hf : Continuous f) (hg : Continuous g) (mf : UniformMean s f) (mg : UniformMean s g) :
    UniformMean s (fun z => f z + g z) := by
  intro ε hε
  obtain ⟨N, hN⟩ := mf (ε/2) (half_pos hε)
  obtain ⟨M, hM⟩ := mg (ε/2) (half_pos hε)
  refine ⟨max N M, fun n hn z => ?_⟩
  rw [avg_plus, integral_add
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    add_sub_add_comm]
  refine (abs_add_le _ _).trans_lt ?_
  exact (add_lt_add (hN n (le_of_max_le_left hn) z)
    (hM n (le_of_max_le_right hn) z)).trans_eq (add_halves ε)

private abbrev Torus := AddCircle (1 : ℝ)

private def turn : Torus ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

private def projectRe (a : ℂ) (g : C(Torus, ℂ)) (z : Circle) : ℝ :=
  (a * g (turn.symm z)).re

private theorem project_cont (a : ℂ) (g : C(Torus, ℂ)) : Continuous (projectRe a g) :=
  Complex.continuous_re.comp (continuous_const.mul (g.continuous.comp turn.symm.continuous))

private theorem fourier_nat (k : ℕ) (z : Circle) :
    fourier k (turn.symm z) = (z : ℂ)^k := by
  have h : (turn.symm z).toCircle = z :=
    (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans (turn.apply_symm_apply z)
  rw [fourier_apply, AddCircle.toCircle_zsmul, h, zpow_natCast, Circle.coe_pow]

private theorem signed_mode {s : Plan} (hs : ∀ k : ℕ, 0 < k → Dies s k)
    (j : ℤ) (a : ℂ) : UniformMean s (projectRe a (fourier j)) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · unfold projectRe
    simp only [fourier_nat]
    exact mode_mean hs k a
  · have h : projectRe a (fourier (-(k : ℤ))) =
        fun z : Circle => (conj a * (z : ℂ)^k).re := by
      funext z
      rw [projectRe, fourier_neg, fourier_nat, ← Complex.conj_re (conj a * (z : ℂ)^k),
        map_mul, Complex.conj_conj]
    rw [h]
    exact mode_mean hs k (conj a)

private theorem span_mean {s : Plan} (hs : ∀ k : ℕ, 0 < k → Dies s k)
    (g : C(Torus, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range fourier)) :
    ∀ a : ℂ, UniformMean s (projectRe a g) := by
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    exact signed_mode hs j
  | zero =>
    intro a
    show UniformMean s (fun z => (a * (0 : C(Torus, ℂ)) (turn.symm z)).re)
    simp only [ContinuousMap.zero_apply, mul_zero]
    exact scalar_mean s _
  | add u v _ _ hu hv =>
    intro a
    have he : projectRe a (u + v) = fun z => projectRe a u z + projectRe a v z := by
      funext z
      simp only [projectRe, ContinuousMap.add_apply, mul_add, Complex.add_re]
    rw [he]
    exact uniform_add (project_cont _ _) (project_cont _ _) (hu a) (hv a)
  | smul b u _ hu =>
    intro a
    have he : projectRe a (b • u) = projectRe (a*b) u := by
      funext z
      simp only [projectRe, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [he]
    exact hu _


/-- Stone–Weierstrass on the additive circle, transported to unit complex numbers. -/
private theorem approx_modes {s : Plan} (hs : ∀ k : ℕ, 0 < k → Dies s k)
    (f : Circle → ℝ) (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Circle → ℝ, Continuous g ∧ UniformMean s g ∧ ∀ z, |f z - g z| ≤ δ := by
  let F : C(Torus, ℂ) := ⟨fun x => (f (turn x) : ℂ),
    Complex.continuous_ofReal.comp (hf.comp turn.continuous)⟩
  have hF : F ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(Torus, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hF δ hδ
  refine ⟨projectRe 1 p, project_cont _ _, span_mean hs p hp 1, fun z => ?_⟩
  have hdist : dist (F (turn.symm z)) (p (turn.symm z)) ≤ δ :=
    (ContinuousMap.dist_apply_le_dist _).trans hd.le
  rw [dist_eq_norm] at hdist
  have h := (Complex.abs_re_le_norm _).trans hdist
  have he : F (turn.symm z) = (f z : ℂ) := by
    change (f (turn (turn.symm z)) : ℂ) = _
    rw [turn.apply_symm_apply]
  rw [he, Complex.sub_re, Complex.ofReal_re] at h
  rw [projectRe, one_mul]
  exact h

/-- The angular limit is uniform in the starting direction and equals normalized Haar mean.
The profile need not be nonnegative for this convergence statement. -/
theorem angular_uniform {s : Plan} (hs : ∀ k : ℕ, 0 < k → Dies s k)
    (f : Circle → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Circle,
      |avg s f n z - ∫ y, f y ∂Mixing.circleProb| < ε := by
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, hm, hclose⟩ := approx_modes hs f hf hδ
  obtain ⟨N, hN⟩ := hm _ hδ
  have hi : |(∫ y, f y ∂Mixing.circleProb) - ∫ y, g y ∂Mixing.circleProb| ≤ ε / 3 := by
    rw [← integral_sub
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := Mixing.circleProb)
      (f := fun z => f z - g z) (C := ε/3)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hclose z)
    simpa only [probReal_univ, mul_one] using h
  refine ⟨N, fun n hn z => ?_⟩
  have h₁ := abs_le.mp (avg_contract s hclose n z)
  have h₂ := abs_lt.mp (hN n hn z)
  have h₃ := abs_le.mp hi
  rw [abs_lt]
  constructor <;> linarith

/-- A continuous nonnegative profile positive at one point has positive limiting mean. -/
theorem angular {s : Plan} (hs : ∀ k : ℕ, 0 < k → Dies s k)
    (f : Circle → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) (hp : ∃ z, 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Circle, Tendsto (fun n => avg s f n z) atTop (𝓝 c) := by
  refine ⟨∫ y, f y ∂Mixing.circleProb, ?_, fun z => Metric.tendsto_atTop.mpr ?_⟩
  · obtain ⟨x, hx⟩ := hp
    exact hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) hn hx.ne'
  · intro ε hε
    obtain ⟨N, hN⟩ := angular_uniform hs f hf ε hε
    exact ⟨N, fun n hn' => by rw [Real.dist_eq]; exact hN n hn' z⟩

end Fifth

