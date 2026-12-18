import Grid
import Mixing
import Mathlib.Data.Int.Interval

/-!
# A genuine cut fee with a persistent two-cycle

Integer threshold cuts measure both coordinate ranges. For the multiplier
`1 + I` the scaled two-step operator maps this fee back to itself on pairs.
-/

open Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Fourth

private def gate (g : ℂ → ℤ) (i : ℤ) := cut (fun x => decide (g x < i))

private def gates (g : ℂ → ℤ) (s : Finset ℤ) (l : List ℂ) :=
  ∑ i ∈ s, gate g i l

private theorem gates_fee (g : ℂ → ℤ) (s : Finset ℤ) : IsFee (gates g s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show gates g ∅ = fun _ => 0 by funext l; simp [gates]]
    exact .zero
  | @insert i s hi ih =>
    have he : gates g (insert i s) = fun l => gate g i l + gates g s l := by
      funext l
      simp only [gates, Finset.sum_insert hi]
    rw [he]
    exact .add (.atom _) ih

private def window (n : ℕ) := Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Each finite configuration crosses only finitely many thresholds. -/
def axisFee (g : ℂ → ℤ) (l : List ℂ) :=
  limUnder atTop (fun n : ℕ => gates g (window n) l)

private lemma gate_constant (g : ℂ → ℤ) (i : ℤ) (l : List ℂ)
    (h : ∀ x ∈ l, ∀ y ∈ l, g x < i ↔ g y < i) : gate g i l = 0 := by
  unfold gate cut
  apply ite_eq_right
  rintro ⟨x, hx, y, hy, hne⟩
  exact hne (by simp [h x hx y hy])

theorem axisFee_fee (g : ℂ → ℤ) : IsFee (axisFee g) := by
  refine IsFee.lim (f := fun n => gates g (window n)) (fun n => gates_fee _ _) ?_
  intro l
  have hb : ∃ N : ℕ, ∀ z ∈ l, -(N : ℤ) ≤ g z ∧ g z ≤ N := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max (g x).natAbs n, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := hn z hz
        omega
  obtain ⟨N, hN⟩ := hb
  have ht : Tendsto (fun n => gates g (window n) l) atTop (𝓝 (gates g (window N) l)) := by
    refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop N).mono fun n hn => ?_)
    have hs : window N ⊆ window n := by
      intro i hi
      simp only [window, Finset.mem_Icc] at *
      omega
    refine (Finset.sum_subset hs ?_).symm
    intro i _ hi
    simp only [window, Finset.mem_Icc] at hi
    refine gate_constant _ _ _ fun x hx y hy => ?_
    have := hN x hx
    have := hN y hy
    omega
  unfold axisFee
  rw [ht.limUnder_eq]
  exact ht

private theorem axisFee_ordered (g : ℂ → ℤ) (x y : ℂ) (h : g x ≤ g y) :
    axisFee g [x, y] = (g y : ℝ) - g x := by
  unfold axisFee
  apply Tendsto.limUnder_eq
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (max (g x).natAbs (g y).natAbs)] with n hn
  have hs : Finset.Ioc (g x) (g y) ⊆ window n := by
    intro i hi
    simp only [window, Finset.mem_Ioc, Finset.mem_Icc] at *
    omega
  calc
    gates g (window n) [x, y] = ∑ i ∈ Finset.Ioc (g x) (g y), gate g i [x, y] := by
      refine (Finset.sum_subset hs ?_).symm
      intro i _ hi
      rw [Finset.mem_Ioc] at hi
      apply gate_constant
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl) b (rfl | rfl) <;> omega
    _ = ∑ _i ∈ Finset.Ioc (g x) (g y), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hx, hy⟩ := Finset.mem_Ioc.mp hi
      unfold gate cut
      exact ite_eq_left ⟨x, by simp, y, by simp, by simp [hx, not_lt.mpr hy]⟩
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Int.cast_natCast, Int.card_Ioc_of_le _ _ h,
        Int.cast_sub]

theorem axisFee_pair (g : ℂ → ℤ) (x y : ℂ) :
    axisFee g [x, y] = |(g x : ℝ) - g y| := by
  rcases le_total (g x) (g y) with h | h
  · rw [axisFee_ordered _ _ _ h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [(axisFee_fee g).sym, axisFee_ordered _ _ _ h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Count each crossed vertical or horizontal integer threshold once. -/
def taxicab (l : List ℂ) : ℝ :=
  axisFee (fun z => ⌊z.re⌋) l + axisFee (fun z => ⌊z.im⌋) l

theorem taxicab_pair (x y : ℂ) (hx : Grid x) (hy : Grid y) :
    taxicab [x,y] = |x.re - y.re| + |x.im - y.im| := by
  rcases hx with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases hy with ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
  simp [taxicab, axisFee_pair, ha, hb, hc, hd]

theorem taxicab_seed : Seed taxicab := by
  refine ⟨.add (axisFee_fee _) (axisFee_fee _), ?_, ?_⟩
  · intro x y hx hy
    simp [taxicab_pair _ _ hx hy, taxicab_pair _ _ (hx.sub hy) grd0]
  · refine ⟨1, grd1, 1, one_pos, fun n => ?_⟩
    rw [taxicab_pair _ _ (grd1.smul n) grd0]
    simp [nsmul_eq_mul]

private lemma evolve_one (k : ℕ) (x : ℂ) :
    evolve (step 1) taxicab (k + 1) [x, 0] =
      evolve (step 1) taxicab k [step 1 * x, 0] +
      evolve (step 1) taxicab k [conj (step 1) * x, 0] := by
  rw [evolve]
  simp only [List.map_cons, List.map_nil, mul_zero]

private lemma odd_step (k : ℕ)
    (he : ∀ x, Grid x → evolve (step 1) taxicab (2*k) [x, 0] = (8 : ℝ)^k * (|x.re| + |x.im|))
    (x : ℂ) (hx : Grid x) :
    evolve (step 1) taxicab (2*k+1) [x, 0] =
      (8 : ℝ)^k * 2 * (|x.re - x.im| + |x.re + x.im|) := by
  rw [evolve_one, he _ ((step_grid 1).mul hx), he _ ((bar_grid 1).mul hx)]
  simp only [step, Nat.cast_one, map_add, map_one, conj_I, mul_re, mul_im, add_re,
    add_im, one_re, one_im, I_re, I_im, neg_re, neg_im, neg_zero, zero_add,
    add_zero, one_mul, neg_one_mul]
  rw [add_comm x.im x.re, sub_neg_eq_add, ← sub_eq_add_neg, abs_sub_comm x.im x.re]
  ring

/-- All even iterates, including stage zero, recover the original norm up to scale. -/
theorem taxicab_even (k : ℕ) (x : ℂ) (hx : Grid x) :
    evolve (step 1) taxicab (2*k) [x, 0] = (8 : ℝ)^k * (|x.re| + |x.im|) := by
  induction k generalizing x with
  | zero => simp [evolve, taxicab_pair _ _ hx grd0]
  | succ k ih =>
    rw [Nat.mul_succ, evolve_one, odd_step k ih _ ((step_grid 1).mul hx),
      odd_step k ih _ ((bar_grid 1).mul hx), pow_succ]
    simp only [step, Nat.cast_one, map_add, map_one, conj_I, mul_re, mul_im, add_re,
      add_im, one_re, one_im, I_re, I_im, neg_re, neg_im, neg_zero, zero_add,
      add_zero, one_mul, neg_one_mul]
    rw [show x.re - x.im - (x.im + x.re) = -(2 * x.im) by ring,
      show x.re - x.im + (x.im + x.re) = 2 * x.re by ring,
      show x.re - -x.im - (x.im + -x.re) = 2 * x.re by ring,
      show x.re - -x.im + (x.im + -x.re) = 2 * x.im by ring]
    simp only [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring

theorem taxicab_odd (k : ℕ) (x : ℂ) (hx : Grid x) :
    evolve (step 1) taxicab (2*k+1) [x, 0] =
      (8 : ℝ)^k * 2 * (|x.re - x.im| + |x.re + x.im|) :=
  odd_step k (taxicab_even k) x hx

theorem taxicab_prices (k : ℕ) (x : ℂ) (hx : Grid x) :
    price (step 1) taxicab (2*k) [x, 0] = |x.re| + |x.im| ∧
    price (step 1) taxicab (2*k+1) [x, 0] = (|x.re - x.im| + |x.re + x.im|) / 2 := by
  unfold price
  rw [taxicab_even k x hx, taxicab_even k 1 grd1, taxicab_odd k x hx, taxicab_odd k 1 grd1]
  simp only [one_re, one_im, abs_one, abs_zero, add_zero, sub_zero, mul_one]
  constructor <;> field_simp
  ring

/-- For the diagonal, normalized prices are exactly 2 and 1 in alternation. -/
theorem taxicab_cycle (k : ℕ) :
    price (step 1) taxicab (2*k) [1 + I, 0] = 2 ∧
    price (step 1) taxicab (2*k+1) [1 + I, 0] = 1 := by
  obtain ⟨h, h'⟩ := taxicab_prices k (1 + I) (grd1.add grdI)
  rw [h, h']
  norm_num

lemma tendsto_stride (i : ℕ) : Tendsto (fun n : ℕ => 2*n+i) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id

theorem taxicab_no_limit (c : ℝ) :
    ¬ Tendsto (fun n => price (step 1) taxicab n [1 + I, 0]) atTop (𝓝 c) := by
  intro hc
  have h₂ : (2 : ℝ) = c :=
    tendsto_nhds_unique (tendsto_nhds_of_eventually_eq
      (Eventually.of_forall fun n => (taxicab_cycle n).1)) (hc.comp (tendsto_stride 0))
  have h₁ : (1 : ℝ) = c :=
    tendsto_nhds_unique (tendsto_nhds_of_eventually_eq
      (Eventually.of_forall fun n => (taxicab_cycle n).2)) (hc.comp (tendsto_stride 1))
  linarith

/-- Both parity subsequences are needed to identify a full limit. -/
theorem parity_tendsto {a : ℕ → ℝ} {c : ℝ} :
    Tendsto a atTop (𝓝 c) ↔
      Tendsto (fun k => a (2*k+2)) atTop (𝓝 c) ∧
      Tendsto (fun k => a (2*k+3)) atTop (𝓝 c) := by
  constructor
  · exact fun h => ⟨h.comp (tendsto_stride 2), h.comp (tendsto_stride 3)⟩
  · rintro ⟨he, ho⟩
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨E, hE⟩ := Metric.tendsto_atTop.mp he ε hε
    obtain ⟨O, hO⟩ := Metric.tendsto_atTop.mp ho ε hε
    refine ⟨2 * max E O + 2, fun n hn => ?_⟩
    obtain ⟨k, h, hk | hk⟩ : ∃ k, max E O ≤ k ∧ (n = 2*k+2 ∨ n = 2*k+3) :=
      ⟨(n-2)/2, by omega⟩
    · exact hk.symm ▸ hE k (by omega)
    · exact hk.symm ▸ hO k (by omega)

theorem first_large : 1 < ‖step 1‖ := by
  have h := step_sq 1
  norm_num at h
  nlinarith [norm_nonneg (step 1)]

def eighth : Circle := unitDir (step 1) (norm_pos_iff.mp (zero_lt_one.trans first_large))

theorem eighth_sq : ((eighth ^ 2 : Circle) : ℂ) = I := by
  rw [Circle.coe_pow]
  change (step 1 / (‖step 1‖ : ℂ)) ^ 2 = I
  rw [div_pow, ← ofReal_pow, step_sq]
  norm_num [step]
  linear_combination I_sq / 2

theorem eighth_four : eighth ^ 4 = -1 := by
  apply Circle.ext
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Circle.coe_mul, eighth_sq,
    Circle.coe_neg, Circle.coe_one, I_mul_I]

end Fourth

namespace Mixing

/-- Average on the four directions accessible at a fixed parity. -/
def quarter (u : Circle) (f : Circle → ℝ) (z : Circle) : ℝ :=
  (f z + f (-z) + f (z * u^2) + f (-(z * u^2))) / 4

variable {u : Circle} (hu : u^4 = -1) (f : Circle → ℝ)

lemma quarter_neg (z : Circle) : quarter u f (-z) = quarter u f z := by
  simp only [quarter, neg_mul, neg_neg]
  ring

include hu

lemma quarter_rot (z : Circle) : quarter u f (z * u^2) = quarter u f z := by
  unfold quarter
  rw [mul_assoc, ← pow_add, hu, mul_neg, mul_one, neg_neg]
  ring

lemma quarter_inv (z : Circle) : quarter u f (z * u⁻¹) = quarter u f (z * u) := by
  rw [← quarter_rot hu f (z * u⁻¹), pow_two, ← mul_assoc, inv_mul_cancel_right]

private lemma avg_two (n : ℕ) (z : Circle) :
    avg u f (n+2) z =
      (2 * avg u f n z + avg u f n (z * u^2) + avg u f n (-(z * u^2))) / 4 := by
  have hi : u⁻¹ * u⁻¹ = -(u^2) := by
    rw [← pow_two, inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_add, hu, neg_neg]
  rw [avg, avg, avg, mul_inv_cancel_right, inv_mul_cancel_right, mul_assoc z u u,
    mul_assoc z u⁻¹ u⁻¹, hi, mul_neg, pow_two]
  ring

/-- Without antipodal symmetry the remaining error decays geometrically. -/
theorem parity_even (k : ℕ) (z : Circle) :
    avg u f (2*k+2) z =
      quarter u f z + (1/2 : ℝ)^k * ((f z - f (-z)) / 4) := by
  induction k generalizing z with
  | zero =>
    rw [avg_two hu]
    simp only [avg, quarter, pow_zero]
    ring
  | succ k ih =>
    rw [Nat.mul_succ, avg_two hu, ih, ih, ih, quarter_neg f, quarter_rot hu, neg_neg, pow_succ]
    ring

theorem parity_odd (k : ℕ) (z : Circle) :
    avg u f (2*k+3) z = quarter u f (z * u) + (1/2 : ℝ)^k *
      ((f (z*u) - f (-(z*u)) + (f (z*u⁻¹) - f (-(z*u⁻¹)))) / 8) := by
  rw [avg, parity_even hu, parity_even hu, quarter_inv hu]
  ring

/-- On even functions the two subsequences are constant from the first step. -/
theorem parity (hf : ∀ z, f (-z) = f z) (k : ℕ) (z : Circle) :
    avg u f (2*k+2) z = quarter u f z ∧
    avg u f (2*k+1) z = quarter u f (z * u) := by
  constructor
  · simp [parity_even hu, hf]
  · cases k with
    | zero =>
      have he : z * u * u^2 = -(z * u⁻¹) := by
        calc
          _ = z * u⁻¹ * u^4 := by
            rw [show u^4 = u * (u * u^2) by rw [pow_succ' u 3, pow_succ' u 2],
              ← mul_assoc (z * u⁻¹), inv_mul_cancel_right, mul_assoc]
          _ = _ := by rw [hu, mul_neg, mul_one]
      simp only [avg, quarter, he, hf]
      ring
    | succ k =>
      rw [Nat.mul_succ, show (2*k+2+1) = 2*k+3 by omega, parity_odd hu]
      simp [hf]

private lemma parity_converges (z : Circle) :
    Tendsto (fun k => avg u f (2*k+2) z) atTop (𝓝 (quarter u f z)) ∧
    Tendsto (fun k => avg u f (2*k+3) z) atTop (𝓝 (quarter u f (z*u))) := by
  have hp : Tendsto (fun k : ℕ => (1/2 : ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have aux (a b : ℝ) : Tendsto (fun k : ℕ => a + (1/2 : ℝ)^k * b) atTop (𝓝 a) := by
    simpa using (hp.mul_const b).const_add a
  simp only [parity_even hu, parity_odd hu]
  exact ⟨aux _ _, aux _ _⟩

theorem parity_limit_iff (z : Circle) (c : ℝ) :
    Tendsto (fun n => avg u f n z) atTop (𝓝 c) ↔
      quarter u f z = c ∧ quarter u f (z*u) = c := by
  obtain ⟨he, ho⟩ := parity_converges hu f z
  rw [Fourth.parity_tendsto]
  exact ⟨fun h => ⟨tendsto_nhds_unique he h.1, tendsto_nhds_unique ho h.2⟩,
    fun h => ⟨h.1 ▸ he, h.2 ▸ ho⟩⟩

end Mixing
