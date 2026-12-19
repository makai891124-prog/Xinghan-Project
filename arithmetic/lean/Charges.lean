import Mathlib

namespace Xinghan.Charges
open Finset
set_option maxHeartbeats 1000000

theorem cost_criterion {ι : Type*} (s : Finset ι) (c f : ι → ℚ)
    {M : ℚ} (hm : 0 < M) (mass : 2*(∑ i ∈ s, |c i|) ≤ M^2)
    (eq : ∑ i ∈ s, c i * f i = M) :
    2 ≤ ∑ i ∈ s, |c i| * f i ^ 2 := by
  have aux : 0 ≤ ∑ i ∈ s, (M^2 * (|c i| * f i ^ 2) - 4*M*(c i*f i) + 4*|c i|) := by
    refine sum_nonneg fun i _ => ?_
    rcases le_total 0 (c i) with hp | hn
    · rw [abs_of_nonneg hp]
      convert mul_nonneg hp (sq_nonneg (M*f i-2)) using 1
      ring
    · rw [abs_of_nonpos hn]
      convert mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (M*f i+2)) using 1
      ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, eq] at aux
  apply le_of_mul_le_mul_left _ (show 0 < M^2 by positivity)
  linarith only [aux,mass]

theorem integer_budget {M m b K L : ℚ} (hp : 0 < M) (hm : 12*m ≤ M)
    (h : 12*m+243+24*b ≤ M) (hk : K ≤ 12*M*b+4*m)
    (hl : L ≤ (121+6*m)*M+K) : 2*L ≤ M^2 := by
  nlinarith only [hp,hm,hk,hl,mul_le_mul_of_nonneg_right h hp.le]

theorem edge_loss (k : ℕ) (u v : ℕ → ℚ)
    (eu : ∑ i ∈ range (k+1), u i = ∑ i ∈ range k, v i)
    (hd : ∀ i < k, u i ≤ v i) (he : ∀ i < k, u (i+1) ≤ v i) :
    u k + u 0 + (∑ i ∈ range k, (|v i-u i| + |v i-u (i+1)|)) = 2*(u 0 + u k) := by
  have aux : (∑ i ∈ range k, (|v i-u i| + |v i-u (i+1)|)) =
      ∑ i ∈ range k, ((v i-u i) + (v i-u (i+1))) := by
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (sub_nonneg.mpr (hd i (mem_range.mp hi))),
        abs_of_nonneg (sub_nonneg.mpr (he i (mem_range.mp hi)))]
  rw [aux, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  have e1 := sum_range_succ u k
  have e2 := sum_range_succ' u k
  linarith

def load (M k i : ℕ) := M / k + if i < M % k then 1 else 0

theorem balancing (M k : ℕ) (hk : 0 < k) : ∑ i ∈ range k, load M k i = M := by
  have hf : (range k).filter (fun i => i < M % k) = range (M % k) := by
    ext i
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun h => h.trans (Nat.mod_lt M hk))
  simp only [load,sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_filter,hf,mul_one]
  exact Nat.div_add_mod M k

theorem monotone (M k i j : ℕ) (hk : 0 < k) (h : i ≤ j) :
    load M (k+1) j ≤ load M k i := by
  have ht : M / (k+1) ≤ M / k := Nat.div_le_div_left (show k ≤ k+1 by omega) hk
  unfold load
  by_cases ht' : M / (k+1) = M / k
  · have hr : M % (k+1) ≤ M % k := by
      have a := Nat.div_add_mod M (k+1)
      have b := Nat.div_add_mod M k
      rw [ht',Nat.add_mul,one_mul] at a
      exact Nat.le_of_add_le_add_left (a := k * (M / k)) (by rw [b]; exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) a.le)
    split_ifs <;> omega
  split_ifs <;> omega

end Xinghan.Charges


