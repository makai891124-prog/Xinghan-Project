import Mathlib

set_option autoImplicit false
namespace Xinghan.WitnessSpread
open Finset

variable {ι : Type*}

/-- Uniform estimate for a row with finitely many signed charges. -/
theorem sum_abs_sq (s : Finset ι) (w : ι → ℝ) (K : ℝ)
    (hk : (s.card : ℝ) ≤ K) :
    (∑ i ∈ s, |w i|)^2 ≤ K * ∑ i ∈ s, w i ^ 2 := by
  have H := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |w i|)
  have H' : (∑ i ∈ s, |w i|)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, w i ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] using H
  exact H'.trans (mul_le_mul_of_nonneg_right hk (by positivity))

/-- Remove entries below a threshold, applying this twice yields the price exclusion. -/
theorem row_threshold (s : Finset ι) (w : ι → ℝ) (K T x r : ℝ)
    (hk : 0 < K) (hs : 2*(s.card : ℝ) ≤ K) (ht : 0 ≤ T)
    (hx : T ≤ |x|) (hr : |x| ≤ |r| + ∑ i ∈ s, |w i|) :
    x^2 ≤ 4 * (r^2 + K * ∑ i ∈ s with T/(2*K) < |w i|, w i ^ 2) := by
  let p := fun i => T/(2*K) < |w i|
  let a := s.filter p
  let b := s.filter fun i => ¬p i
  have hsplit : (∑ i ∈ a, |w i|)+(∑ i ∈ b, |w i|) = ∑ i ∈ s, |w i| :=
    sum_filter_add_sum_filter_not s p _
  have n : (b.card : ℝ) ≤ s.card := by exact_mod_cast card_filter_le _ _
  have lo : (∑ i ∈ b, |w i|) ≤ T/4 := by
    have h := sum_le_card_nsmul b (fun i => |w i|) (T/(2*K))
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    rw [nsmul_eq_mul,← mul_div_assoc] at h
    refine h.trans ((div_le_iff₀ (by positivity : 0 < 2*K)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right (show 2*(b.card : ℝ) ≤ K by linarith) ht]
  let z := ∑ i ∈ a, |w i|
  have hsmall : 3*|x| ≤ 4*(|r|+z) := by
    unfold z
    linarith only [hr,hx,hsplit,lo]
  have hp : (3*|x|)^2 ≤ (4*(|r|+z))^2 :=
    pow_le_pow_left₀ (by positivity) hsmall 2
  have na : (a.card : ℝ) ≤ s.card := by exact_mod_cast card_filter_le _ _
  have hc : z^2 ≤ K * ∑ i ∈ a, w i^2 := sum_abs_sq a w K (by linarith)
  change x^2 ≤ 4 * (r^2 + K * ∑ i ∈ a, w i ^ 2)
  nlinarith only [hp,hc,sq_nonneg (|r|-z),sq_abs r,sq_abs x,sq_nonneg x]

/-- One-sided row and column estimates for the off-diagonal incidences. -/
theorem asymmetric_overlap (s : Finset ι) (m a b : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (x y : ℝ)
    (hx : (∑ i ∈ s, m i * a i ^ 2) ≤ x)
    (hy : (∑ i ∈ s, m i * b i ^ 2) ≤ y) :
    (∑ i ∈ s, m i * |a i| * |b i|)^2 ≤ x*y := by
  have ha : 0 ≤ ∑ i ∈ s, m i * a i ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hm i hi) (sq_nonneg _)
  have hb : 0 ≤ ∑ i ∈ s, m i * b i ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (hm i hi) (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul hx hy hb (ha.trans hx))
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (m i)*|a i|)
    (fun i => Real.sqrt (m i)*|b i|)
  have h1 (f : ι → ℝ) : ∑ i ∈ s, (Real.sqrt (m i)*|f i|)^2 =
      ∑ i ∈ s, m i * f i ^ 2 := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [mul_pow,Real.sq_sqrt (hm i hi),sq_abs]
  rw [h1,h1] at h
  convert h using 2
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = (Real.sqrt (m i))^2* |a i| * |b i| := by rw [Real.sq_sqrt (hm i hi)]
    _ = _ := by ring

theorem tail_propagation (C B D T K : ℝ)
    (h1 : C ≤ 4*K^2*B) (h2 : B/2 ≤ 4*K*D+4*K^2*T) :
    C ≤ 32*K^3*D+32*K^4*T := by
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg K)]

theorem discard_bound (C D K x : ℝ)
    (hK : 0 < K) (h : C ≤ 32*K^3*D) (h' : x ≤ 2*D + 2*K*C) :
    x ≤ (2+64*K^4)*D := by
  linarith only [h',mul_le_mul_of_nonneg_left h hK.le]

/-- An opposite signed extension in a row on which the observable is small. -/
theorem opposite_peer (s : Finset ι) (w : ι → ℝ) (K x r : ℝ)
    (hk : 0 < K) (hs : (s.card : ℝ) ≤ K)
    (h : r = x + ∑ i ∈ s, w i) (small : |r| < |x|/2) :
    ∃ i ∈ s, x*w i < 0 ∧ |x|/(2*K) < |w i| := by
  by_contra! hn
  have hx : 0 < |x| := by linarith [abs_nonneg r]
  have he : ∀ i ∈ s, -(x*w i) ≤ |x| * (|x|/(2*K)) := by
    intro i hi
    rcases lt_or_ge (x*w i) 0 with hl | hr
    · exact le_trans (neg_le_abs _) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hn i hi hl) hx.le)
    · exact le_trans (neg_nonpos.mpr hr) (by positivity)
  have hz := sum_le_card_nsmul s (fun i => -(x*w i)) _ he
  rw [nsmul_eq_mul,sum_neg_distrib,← mul_sum] at hz
  have ht : -(x * ∑ i ∈ s, w i) ≤ |x|^2/2 := by
    refine hz.trans ((mul_le_mul_of_nonneg_right hs (by positivity :
      0 ≤ |x| * (|x|/(2*K)))).trans ?_)
    field_simp
    linarith
  have hxr : x*r < |x|^2/2 := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul]
    nlinarith only [mul_lt_mul_of_pos_left small hx]
  rw [h] at hxr
  nlinarith only [hxr,ht,sq_abs x]

theorem bad_mass_bound (K C B D r u v M : ℝ)
    (hk : 0 < K) (hb : 0 ≤ B) (hc : C ≤ 4*K^2*B)
    (hm : 0 < M) (hr : 16*K^3 ≤ r*M)
    (hd : 4*K*D ≤ r*B/4) (hu : u ≤ r*B/4) (hv : v*M ≤ K*C) :
    4*K*D+u+v ≤ r*B := by
  have hvb : v ≤ r*B/4 := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hv,mul_le_mul_of_nonneg_left hc hk.le,
      mul_le_mul_of_nonneg_right hr hb]
  have hp : 0 ≤ r := by
    apply le_of_mul_le_mul_right _ hm
    rw [zero_mul]
    exact le_trans (by positivity) hr
  linarith only [hd,hu,hvb,mul_nonneg hp hb]

/-- The mass left unpaired by an opposite-sign fractional matching. -/
theorem unmatched_l1 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a+b - 2*(a*b / max a b) = |a-b| := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, abs_of_nonpos (by linarith : a-b ≤ 0)]
    rcases hb.eq_or_lt with hz|hp
    · have : a = 0 := by linarith
      simp [this,← hz]
    · rw [mul_div_cancel_right₀ _ hp.ne']
      ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ a-b)]
    rcases ha.eq_or_lt with hz|hp
    · have : b = 0 := by linarith
      simp [this,← hz]
    · rw [mul_div_cancel_left₀ _ hp.ne']
      ring

/-- A reversible subprobability transition remains dominated after path pruning. -/
theorem reversible_upper (s : Finset ι) (p r : ι → ℝ) (T : ι → ι → ℝ)
    (i : ι) (hp : 0 ≤ p i) (dom : ∀ j ∈ s, r j ≤ p j)
    (pos : ∀ j ∈ s, 0 ≤ T j i)
    (rev : ∀ j ∈ s, p j * T j i = p i * T i j)
    (h : ∑ j ∈ s, T i j ≤ 1) :
    ∑ j ∈ s, r j * T j i ≤ p i := by
  calc
    _ ≤ ∑ j ∈ s, p j * T j i := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (dom j hj) (pos j hj)
    _ = ∑ j ∈ s, p i * T i j := sum_congr rfl rev
    _ ≤ p i := by rw [← mul_sum]; exact mul_le_of_le_one_right hp h

/-- The ordered opposite-sign flow dominates the sum of diagonal charges minus the residual. -/
theorem quadratic_transport (s : Finset ι) (w : ι → ℝ) :
    (∑ i ∈ s, w i ^ 2) - (∑ i ∈ s, w i)^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, if w i*w j < 0 then |w i*w j| else 0 := by
  have h : (∑ i ∈ s, w i ^ 2) ≤ (∑ i ∈ s, ∑ j ∈ s, w i*w j) +
      ∑ i ∈ s, ∑ j ∈ s, if w i*w j < 0 then |w i*w j| else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_add_distrib]
    have hn : ∀ j ∈ s, 0 ≤ w i*w j + if w i*w j < 0 then |w i*w j| else 0 := by
      intro j hj
      split
      · linarith [neg_le_abs (w i*w j)]
      · linarith
    refine le_trans ?_ (single_le_sum hn hi)
    rw [ite_eq_right (not_lt.mpr (mul_self_nonneg (w i))),sq,add_zero]
  rw [← sum_mul_sum] at h
  rw [sq]
  linarith only [h]

end Xinghan.WitnessSpread

#print axioms Xinghan.WitnessSpread.sum_abs_sq
#print axioms Xinghan.WitnessSpread.row_threshold
#print axioms Xinghan.WitnessSpread.asymmetric_overlap
#print axioms Xinghan.WitnessSpread.tail_propagation
#print axioms Xinghan.WitnessSpread.discard_bound
#print axioms Xinghan.WitnessSpread.opposite_peer

#print axioms Xinghan.WitnessSpread.bad_mass_bound

#print axioms Xinghan.WitnessSpread.unmatched_l1
#print axioms Xinghan.WitnessSpread.reversible_upper

#print axioms Xinghan.WitnessSpread.quadratic_transport

