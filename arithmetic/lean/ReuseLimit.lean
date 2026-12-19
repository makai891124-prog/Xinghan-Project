import IntegerTally

namespace Xinghan.Parity
open Finset

/-- A residual equal to minus an indicator fixes the total imbalance
on its support. The unit column matters here. -/
theorem forced_sum {N j : ℕ} (hn : 0 < N) (a : ℕ → ℤ)
    (ha : ∀ B ∈ cheap N (activeRows N j),
      (∑ p ∈ (activeRows N j).filter (fun p => B ⊆ lab N p), a p) = 0)
    (w : ℕ →₀ ℚ) (hw : allowed N w) (P : ℕ → Prop) [DecidablePred P]
    (hr : ∀ p ∈ activeRows N j, residual N w p = if P p then -1 else 0) :
    (∑ p ∈ (activeRows N j).filter P, a p) = -(∑ p ∈ activeRows N j, a p) := by
  let z := fun p => (a p : ℚ)
  have hb : blind N j z := by
    intro B hB
    have he := (scaled N j a z 1 (fun p _ => (one_mul _).symm)).1 B
    simpa [ha B hB] using he.symm
  have e := (blind_iff N j hn _).mp hb w hw
  have e' : (∑ p ∈ activeRows N j, z p * residual N w p) - ∑ p ∈ activeRows N j, z p = 0 := by
    simpa only [mul_sub,mul_one,sum_sub_distrib,residual] using e
  have eq : (∑ p ∈ activeRows N j, z p * residual N w p) =
      -(∑ p ∈ (activeRows N j).filter P, z p) := by
    rw [sum_filter,← sum_neg_distrib]
    exact sum_congr rfl fun p hp => by rw [hr p hp]; split <;> simp
  rw [eq] at e'
  have he : (∑ p ∈ (activeRows N j).filter P, z p) = -(∑ p ∈ activeRows N j, z p) := by
    linarith
  unfold z at he
  exact_mod_cast he

theorem unit_limit (R : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (a : ℕ → ℤ)
    (h : (∑ p ∈ R.filter P, a p) = -(∑ p ∈ R, a p))
    (ha : ∀ p ∈ R, |a p| ≤ 1)
    (hp : 0 < ∑ p ∈ R, (a p)^2)
    (he : 2 * (∑ p ∈ R, (a p)^2) ≤ (∑ p ∈ R, a p)^2) :
    6 ≤ (R.filter P).card := by
  have hb : |∑ p ∈ R, a p| ≤ ((R.filter P).card : ℤ) := by
    rw [← abs_neg,← h]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s:=R.filter P) (f:=fun p => |a p|) (g:=fun _ => (1:ℤ))
      (fun p hp => ha p (mem_filter.mp hp).1)
  have hc : |∑ p ∈ R, a p| * 3 ≤ ∑ p ∈ R, (a p)^2 := by
    have hd : |(∑ p ∈ R, a p) - 2 * (∑ p ∈ R.filter P, a p)| ≤ ∑ p ∈ R, (a p)^2 := by
      rw [sum_filter,mul_sum,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
      have ha' := abs_le.mp (ha p hp)
      have : a p = -1 ∨ a p = 0 ∨ a p = 1 := by omega
      rcases this with e|e|e <;> rw [e] <;> split <;> norm_num
    rw [h,show (∑ p ∈ R,a p) - 2 * -(∑ p ∈ R,a p) = (∑ p ∈ R,a p)*3 by ring, abs_mul,
      abs_of_pos (by decide : (0:ℤ)<3)] at hd
    exact hd
  rw [← sq_abs] at he
  have hz : 0 < |∑ p ∈ R, a p| := by
    by_contra! hn
    rw [le_antisymm hn (abs_nonneg _)] at he
    norm_num at he
    omega
  have hk : 6 ≤ |∑ p ∈ R, a p| := by
    apply le_of_mul_le_mul_right _ hz
    nlinarith
  exact_mod_cast hk.trans hb

end Xinghan.Parity
