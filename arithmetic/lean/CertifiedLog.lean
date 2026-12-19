import Mathlib
namespace Xinghan.CertifiedLog
open Finset
set_option maxHeartbeats 1000000

noncomputable def approx (z : ℝ) :=
  (2:ℝ) * ∑ i ∈ range 30, (⌊(10:ℝ)^18 * (z^(2*i+1)/(2*(i:ℝ)+1))⌋:ℝ)

theorem accuracy (z : ℝ) (hz : 0 ≤ z) (hh : z ≤ 1/2) :
    approx z ≤ 10^18 * Real.log ((1+z)/(1-z)) ∧
      10^18 * Real.log ((1+z)/(1-z)) ≤ approx z + 62 := by
  let f : ℕ → ℝ := fun i => z^(2*i+1)/(2*(i:ℝ)+1)
  let p : ℝ := 10^18
  let a : ℕ → ℝ := fun i => (⌊p*f i⌋:ℝ)
  have h0 : 0 < p := by unfold p; norm_num
  have h1 : ∑ i ∈ range 30, a i ≤ p * ∑ i ∈ range 30, f i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => Int.floor_le _)
  have h2 : p * ∑ i ∈ range 30, f i ≤ (∑ i ∈ range 30, a i) + 30 := by
    calc
      _ = ∑ i ∈ range 30, p*f i := mul_sum _ _ _
      _ ≤ ∑ i ∈ range 30, (a i + 1) :=
        sum_le_sum (fun i _ => (Int.lt_floor_add_one (p*f i)).le)
      _ = _ := by rw [sum_add_distrib];simp
  have u := Real.sum_range_le_log_div hz (show z < 1 by linarith) 30
  have v := Real.log_div_le_sum_range_add hz (show z < 1 by linarith) 30
  have tail : p*(z^(2*30+1)/(1-z^2)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < 1-z^2 by nlinarith)]
    have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hh (2*30+1)) h0.le
    unfold p at *
    norm_num at k ⊢
    nlinarith
  change 2*(∑ i ∈ range 30, a i) ≤ p * Real.log ((1+z)/(1-z)) ∧
    p * Real.log ((1+z)/(1-z)) ≤ 2*(∑ i ∈ range 30, a i) + 62
  change ∑ i ∈ range 30, f i ≤ _ at u
  change _ ≤ (∑ i ∈ range 30, f i) + _ at v
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_left u h0.le]
  · linarith only [h2,tail,mul_le_mul_of_nonneg_left v h0.le]

theorem ratio {n m : ℝ} (hm : 0 < m) (hl : m ≤ n) (hh : n ≤ 3*m) :
    approx ((n-m)/(n+m)) ≤ 10^18 * Real.log (n/m) ∧
      10^18 * Real.log (n/m) ≤ approx ((n-m)/(n+m)) + 62 := by
  have hp : 0 < n+m := by linarith
  have k := accuracy ((n-m)/(n+m)) (div_nonneg (by linarith) hp.le)
    (by rw [div_le_iff₀ hp];linarith)
  have h : (1+(n-m)/(n+m))/(1-(n-m)/(n+m)) = n/m := by
    have hp' : 0 < 1-(n-m)/(n+m) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
    rw [div_eq_div_iff hp'.ne' hm.ne']
    field_simp; ring
  rw [h] at k
  exact k

end Xinghan.CertifiedLog


