import TwinGram

namespace Xinghan.Twin
open Finset
variable {I : Type*}

/-- Counting large differences costs at most one point per shift, per centre. -/
theorem translated (B : Finset ℕ) (H : Finset ℤ) (m : ℕ) :
    (B.filter fun (n:ℕ) => (m:ℤ) - (n:ℤ) ∈ H).card ≤ H.card := by
  apply card_le_card_of_injOn (fun n => (m:ℤ) - (n:ℕ))
  · exact fun _ h => (mem_filter.mp h).2
  · intro x hx y hy h
    change (m:ℤ)-(x:ℤ) = (m:ℤ)-(y:ℤ) at h
    omega

theorem row_cap (B : Finset ℕ) (H : Finset ℤ) (C : ℕ → ℕ → ℝ)
    {U e : ℝ} (hu : 0 ≤ U) (he : 0 ≤ e)
    (hall : ∀ m ∈ B, ∀ n ∈ B, |C m n| ≤ U)
    (hsmall : ∀ m ∈ B, ∀ n ∈ B, (m:ℤ) - (n:ℕ) ∉ H → |C m n| ≤ e) (m : ℕ) (hm : m ∈ B) :
    ∑ n ∈ B, |C m n| ≤ B.card * e + H.card * U := by
  calc
    _ ≤ ∑ n ∈ B, (e + if (m:ℤ) - (n:ℕ) ∈ H then U else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · exact (hall m hm n hn).trans (le_add_of_nonneg_left he)
      · rename_i h
        simpa using hsmall m hm n hn h
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (translated B H m)) hu)

/-- A common test on a selected set, allowing different signs at each point. -/
theorem arbitrary_test (B : Finset ℕ) (H : Finset ℤ) (s : Finset I)
    (f : ℕ → I → ℝ) (w : I → ℝ) {L U e : ℝ} (hl : 0 ≤ L) (hu : 0 ≤ U) (he : 0 ≤ e)
    (hall : ∀ m ∈ B, ∀ n ∈ B, |dot s (f m) (f n)| ≤ U)
    (hsmall : ∀ m ∈ B, ∀ n ∈ B, (m:ℤ) - (n:ℕ) ∉ H → |dot s (f m) (f n)| ≤ e)
    (h : ∀ m ∈ B, L ≤ |dot s (f m) w|) :
    (B.card:ℝ) * (L^2 - e * dot s w w) ≤ H.card * U * dot s w w := by
  let c (m : ℕ) : ℝ := if 0 ≤ dot s (f m) w then 1 else -1
  let v (m : ℕ) (i : I) := c m * f m i
  have eq1 (m : ℕ) : dot s (v m) w = |dot s (f m) w| := by
    have hx : dot s (v m) w = c m * dot s (f m) w := by
      simp only [v,dot,mul_sum,mul_assoc]
    rw [hx]
    unfold c
    split <;> rename_i hi
    · rw [one_mul,abs_of_nonneg hi]
    · rw [neg_one_mul,abs_of_neg (lt_of_not_ge hi)]
  have eq2 (m n : ℕ) : dot s (v m) (v n) ≤ |dot s (f m) (f n)| := by
    have hx : dot s (v m) (v n) = c m * c n * dot s (f m) (f n) := by
      simp only [v,dot,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    refine le_trans (le_abs_self _) (le_of_eq ?_)
    have cc (x : ℕ) : |c x| = 1 := by unfold c; split <;> norm_num
    rw [hx,abs_mul,abs_mul,cc,cc,one_mul,one_mul]
  have h1 : (B.card:ℝ)*L ≤ ∑ m ∈ B, dot s (v m) w := by
    have hs : ∑ _m ∈ B, L ≤ ∑ m ∈ B, dot s (v m) w := by
      exact sum_le_sum fun m hm => (h m hm).trans_eq (eq1 m).symm
    simpa using hs
  have h2 : ∑ m ∈ B, ∑ n ∈ B, dot s (v m) (v n) ≤
      (B.card:ℝ)*(B.card * e + H.card * U) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun m hm => (sum_le_sum fun n _ => eq2 m n).trans
      (row_cap B H (fun i j => dot s (f i) (f j)) hu he hall hsmall m hm)
  have bound := (pow_le_pow_left₀ (by positivity) h1 2).trans
    ((contract B s v w).trans (mul_le_mul_of_nonneg_right h2 (dot_nonneg _ _)))
  by_cases hp : 0 < (B.card:ℝ)
  · apply le_of_mul_le_mul_left _ hp
    linarith only [bound]
  · have hh : (B.card:ℝ) = 0 := by have := Nat.cast_nonneg (α:=ℝ) B.card; linarith
    rw [hh, zero_mul]
    exact mul_nonneg (by positivity) (dot_nonneg _ _)

end Xinghan.Twin
