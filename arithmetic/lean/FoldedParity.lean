import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Xinghan.FoldedParity

open Finset

section Pair
variable {ι : Type*} [Fintype ι]

/-- Pair d with m/d. Opposite Möbius signs make the two halves agree. -/
theorem parity_fold (flip : Equiv.Perm ι) (a t : ι → ℝ)
    (ha : ∀ i, a (flip i) = -a i) (ht : ∀ i, t (flip i) = 1-t i) :
    (∑ i, a i * max (1-2*t i) 0) = (∑ i, a i * (1-2*t i)) / 2 := by
  let b : ι → ℝ := fun i => a i * max (1-2*t i) 0
  have f : ∀ i, a i * (1-2*t i) = b i + b (flip i) := by
    intro i
    dsimp [b]
    rw [ha, ht]
    rcases le_total 0 (1-2*t i) with h|h
    · rw [max_eq_left h, max_eq_right (show 1-2*(1-t i) ≤ 0 by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (show 0 ≤ 1-2*(1-t i) by linarith)]
      ring
  simp_rw [f]
  rw [sum_add_distrib, Equiv.sum_comp flip b]
  change (∑ i, b i) = _
  ring

theorem prime_detector (flip : Equiv.Perm ι) (a t : ι → ℝ)
    (ha : ∀ i, a (flip i) = -a i) (ht : ∀ i, t (flip i) = 1-t i)
    (hz : ∑ i, a i = 0) :
    (∑ i, a i * max (1-2*t i) 0) = -∑ i, a i * t i := by
  rw [parity_fold flip a t ha ht]
  have eq : ∀ i, a i * (1-2*t i) = a i - 2 * (a i*t i) := by intro i; ring
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, hz]
  ring

end Pair

section Weighted
variable {ι : Type*}

theorem joint_l1 (s : Finset ι) (B : ι → ℝ) (m v : ℝ)
    (hm : (s.card : ℝ) ≤ m) (hv : ∑ i ∈ s, B i ^ 2 ≤ v) :
    (∑ i ∈ s, |B i|)^2 ≤ m * v := by
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |B i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at cs
  exact cs.trans (mul_le_mul hm hv (sum_nonneg (fun i _ => sq_nonneg _))
    (le_trans (by positivity) hm))

/-- Averaging over the free largest prime permits imposing the shifted sieve. -/
theorem move_average (s : Finset ι) (f : ι → ℝ) (x e : ℝ)
    (h : ∀ i ∈ s, |x - f i| ≤ e) :
    s.card * x^2 ≤ 2 * ∑ i ∈ s, f i ^ 2 + 2 * ((s.card : ℝ) * e^2) := by
  have g : ∀ i ∈ s, x^2 ≤ 2 * f i ^ 2 + 2 * e^2 := by
    intro i hi
    have z := pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
    rw [sq_abs] at z
    nlinarith [sq_nonneg (x - 2 * f i)]
  simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using sum_le_sum g

/-- Signed lower weights can be used after bounding two nonnegative sums. -/
theorem twisted_upper (s : Finset ι) (p z : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, |z i| ≤ 1) :
    |∑ i ∈ s, z i * p i| ≤ ∑ i ∈ s, p i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (hp i hi)]
  exact mul_le_of_le_one_left (hp i hi) (hz i hi)

/-- The product of the upper weights dominates the target minus all gaps. -/
theorem append_bound {a b c d e f : ℝ} (ha : 0 ≤ a)
    (hu : a ≤ b) (hv : d ≤ e) (hl : b-a ≤ c) (hr : e-d ≤ f)
    (he : 0 ≤ e) : b*e-a*d ≤ c*e+b*f := by
  calc
    b*e-a*d = (b-a)*e+a*(e-d) := by ring
    _ ≤ c*e+b*f := add_le_add (mul_le_mul_of_nonneg_right hl he)
      (mul_le_mul hu hr (sub_nonneg.mpr hv) (ha.trans hu))

end Weighted

theorem take_layer (a b : ℝ) : a ≤ a+b ∨ a ≤ a-b := by
  rcases le_total 0 b with h|h
  · left; linarith
  · right; linarith

theorem block_lower {K V e w t C : ℝ}
    (he : 0 < e) (hv : 0 ≤ V) (hw : 0 ≤ w)
    (ht : 5*w/11 ≤ t) (hk : e*V ≤ K)
    (hc : C ≤ e*V*w/11) : 4*e*V*w/11 ≤ K*t - C := by
  have h := mul_le_mul hk ht (by positivity) ((mul_nonneg he.le hv).trans hk)
  linarith

theorem deficient_prefix {A S y x : ℝ}
    (lower : A*S-x ≤ y) (bad : y ≤ A*S/2) : A*S ≤ 2*x := by linarith

theorem signed_three {x y z : ℝ} (h : x+y-z=1) :
    1 ≤ 3*(x^2+y^2+z^2) := by
  have t : (x+y-z)^2 = 1 := by rw [h]; norm_num
  nlinarith [sq_nonneg (x-y), sq_nonneg (x+z), sq_nonneg (y+z)]

theorem side_pair {x y z w : ℝ} :
    (x-y-z+w)^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
  nlinarith [sq_nonneg (x+y),sq_nonneg (x+z),sq_nonneg (x-w),
    sq_nonneg (y-z),sq_nonneg (y+w),sq_nonneg (z+w)]

theorem signed_seven {x y z w a b c : ℝ} (h : x+y+z-w+a+b+c=2) :
    4 ≤ 7*(x^2+y^2+z^2+w^2+a^2+b^2+c^2) := by
  have v : (x+y+z-w+a+b+c)^2 = 4 := by rw [h]; norm_num
  nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x+w),sq_nonneg (x-a),
    sq_nonneg (x-b),sq_nonneg (x-c),sq_nonneg (y-z),sq_nonneg (y+w),sq_nonneg (y-a),
    sq_nonneg (y-b),sq_nonneg (y-c),sq_nonneg (z+w),sq_nonneg (z-a),
    sq_nonneg (z-b),sq_nonneg (z-c),sq_nonneg (w+a),sq_nonneg (w+b),sq_nonneg (w+c),
    sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

end Xinghan.FoldedParity

#print axioms Xinghan.FoldedParity.parity_fold
#print axioms Xinghan.FoldedParity.prime_detector
#print axioms Xinghan.FoldedParity.joint_l1
#print axioms Xinghan.FoldedParity.move_average
#print axioms Xinghan.FoldedParity.twisted_upper
#print axioms Xinghan.FoldedParity.append_bound
#print axioms Xinghan.FoldedParity.take_layer
#print axioms Xinghan.FoldedParity.block_lower
#print axioms Xinghan.FoldedParity.deficient_prefix
#print axioms Xinghan.FoldedParity.signed_three
#print axioms Xinghan.FoldedParity.side_pair
#print axioms Xinghan.FoldedParity.signed_seven
