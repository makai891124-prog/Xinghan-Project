import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Xinghan.CompositeCross

/-- The singleton and double hidden tests have no common external position. -/
theorem disjoint {N D p u v w : ℕ} (hD : 0 < D)
    (a : p + D*u = N) (b : p + D*(v*w) = N)
    (hp : u.Prime) (hv : 1 < v) (hw : 1 < w) : False := by
  have eq := Nat.eq_of_mul_eq_mul_left hD (show D*u = D*(v*w) by omega)
  have hd : v ∣ u := by rw [eq]; exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with q|q
  · omega
  · have lt : v < v*w := by nlinarith
    omega

/-- Exact contribution of a product of two distinct primes after normalization. -/
theorem two_factors (a b : ℝ) (hs : a+b=1) (ha : a ≤ b) :
    1 - max (1-2*a) 0 - max (1-2*b) 0 = 2*a := by
  rw [max_eq_left (show 0 ≤ 1-2*a by linarith),
      max_eq_right (show 1-2*b ≤ 0 by linarith)]
  linarith

/-- Three complementary pairs of divisors remain when Omega=4. -/
theorem four_factors (a b c d : ℝ) (hs : a+b+c+d=1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1/2) :
    -1 + |1-2*a-2*b| + |1-2*a-2*c| + |1-2*a-2*d| ≤ 0 := by
  rw [abs_of_nonneg (show 0 ≤ 1-2*a-2*b by linarith),
      abs_of_nonneg (show 0 ≤ 1-2*a-2*c by linarith)]
  rcases le_total 0 (1-2*a-2*d) with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

/-- Greedy grouping into a middle divisor. -/
theorem middle (u : ℝ) (h : 1/3 ≤ u) (h' : u ≤ 2/3) :
    1/3 ≤ min u (1-u) ∧ min u (1-u) ≤ 1/2 := by
  constructor
  · exact le_min h (by linarith)
  · rcases le_total u (1-u) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

variable {ι : Type*}
open Finset

/-- The separating set of prime moduli can be chosen *after* observing both
samples because the total error is bounded on arbitrary subsets. -/
theorem shared_mass (S : Finset ι) (f g A : ι → ℝ) (e : ℝ)
    (hf : ∀ U ⊆ S, ∑ i ∈ U, f i ≤ ∑ i ∈ U, A i + e)
    (hg : ∀ U ⊆ S, ∑ i ∈ U, g i ≤ ∑ i ∈ U, A i + e) :
    (∑ i ∈ S, f i) + (∑ i ∈ S, g i)
       ≤ (∑ i ∈ S, A i) + (∑ i ∈ S, min (f i) (g i)) + 2*e := by
  classical
  let P : ι → Prop := fun i => g i ≤ f i
  have a := hf (S.filter P) (filter_subset _ _)
  have b := hg (S.filter (fun i => ¬P i)) (filter_subset _ _)
  have c : (∑ i ∈ S, min (f i) (g i)) =
      (∑ i ∈ S.filter P, g i) + (∑ i ∈ S.filter (fun i => ¬P i), f i) := by
    rw [← sum_filter_add_sum_filter_not S P (fun i => min (f i) (g i))]
    congr 1
    · exact sum_congr rfl (fun i hi => min_eq_right (show g i ≤ f i from
        (mem_filter.mp hi).2))
    · exact sum_congr rfl (fun i hi => min_eq_left (le_of_not_ge
        (show ¬ g i ≤ f i from (mem_filter.mp hi).2)))
  rw [c, ← sum_filter_add_sum_filter_not S P A,
    ← sum_filter_add_sum_filter_not S P f, ← sum_filter_add_sum_filter_not S P g]
  linarith

/-- The denominator may use signed weights. Only the positive part enters
the lower bound, with the remaining terms charged to the middle class. -/
theorem separate {P Q U V I : ℝ} (hp : 199/100 ≤ P+U) (hq : 199/100 ≤ Q+V)
    (cap : P+Q ≤ 397/100 + I) : 1/100 ≤ U+V+I := by linarith

theorem match_min (a b x y C : ℝ) (hx : x ≤ C*a) (hy : y ≤ C*b)
    (_hc : 0 ≤ C) : min x y ≤ C * min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans hx
  · rw [min_eq_right h]; exact (min_le_right _ _).trans hy

/-- Finite arithmetic consequence of matching two different external values. -/
theorem bridge (D r b c u v k : ℤ)
    (hD : 0 < D) (h : r*b+D*u = r*c+D*v)
    (hk : b-c = D*k) : v-u = r*k := by
  apply mul_left_cancel₀ (ne_of_gt hD)
  calc
    D*(v-u) = r*(b-c) := by linarith
    _ = D*(r*k) := by rw [hk]; ring

end Xinghan.CompositeCross

#print axioms Xinghan.CompositeCross.disjoint
#print axioms Xinghan.CompositeCross.two_factors
#print axioms Xinghan.CompositeCross.four_factors
#print axioms Xinghan.CompositeCross.middle
#print axioms Xinghan.CompositeCross.shared_mass
#print axioms Xinghan.CompositeCross.separate
#print axioms Xinghan.CompositeCross.match_min
#print axioms Xinghan.CompositeCross.bridge
