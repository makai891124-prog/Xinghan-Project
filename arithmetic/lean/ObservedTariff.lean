import Mathlib
namespace Xinghan.EmpiricalTariff
noncomputable section
open Real

def cost (total hits : ℝ) := Real.log total - Real.log hits

theorem serial (n a b : ℝ) :
    cost n a + cost a b = cost n b := by
  unfold cost
  ring

theorem order (n a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    cost n a < cost n b ↔ b < a := by
  unfold cost
  rw [sub_lt_sub_iff_left, Real.log_lt_log_iff hb ha]

theorem independent (n a b c : ℝ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : cost n c = cost n a + cost n b ↔ n*c = a*b := by
  have h : Real.log (n*c) = Real.log (a*b) ↔ n*c = a*b :=
    (Real.strictMonoOn_log.injOn.eq_iff (mul_pos hn hc) (mul_pos ha hb))
  rw [← h,Real.log_mul hn.ne' hc.ne',Real.log_mul ha.ne' hb.ne']
  unfold cost
  constructor <;> intro h' <;> linarith

theorem flip : cost 784 79 < cost 784 65 ∧ cost 197 18 < cost 197 17 := by
  constructor
  · rw [order _ _ _ (by norm_num) (by norm_num)]
    norm_num
  · rw [order _ _ _ (by norm_num) (by norm_num)]
    norm_num

theorem robust (a b x y ε : ℝ)
    (h : |x-a| ≤ ε) (k : |y-b| ≤ ε) (d : 2*ε < b-a) : x < y := by
  linarith [(abs_le.mp h).2,(abs_le.mp k).1]

theorem tensor (a b c x y z ε : ℝ)
    (h : |x-a| ≤ ε) (k : |y-b| ≤ ε) (l : |z-c| ≤ ε) (eq : c = a+b) :
    |z-x-y| ≤ 3*ε := by
  rcases abs_le.mp h with ⟨h₁,h₂⟩
  rcases abs_le.mp k with ⟨k₁,k₂⟩
  rcases abs_le.mp l with ⟨l₁,l₂⟩
  rw [abs_le]
  constructor <;> linarith

theorem inner (n a b c : ℝ) :
    2 * (cost n c - (cost n a + cost n b)/2) =
       Real.log a + Real.log b - 2 * Real.log c := by
  unfold cost
  ring

theorem pins (u x err B : ℝ) (hr : |1 - x| ≤ B * err)
    (h : |x| ≤ u) : 1 ≤ u + B * err := by
  linarith [(abs_le.mp h).2,(abs_le.mp hr).2]

theorem obstruction (u err B : ℝ) (h : 1 ≤ u + B * err)
    (ht : u ≤ 1/2) : (1:ℝ)/4 ≤ B^2 * err^2 := by
  rw [← mul_pow]
  nlinarith [sq_nonneg (B*err - 1/2)]

theorem imbalance (a b c : ℝ) (h : |a - b| ≤ c) (k : |a + b| ≤ c) :
    |a| ≤ c ∧ |b| ≤ c := by
  rcases abs_le.mp h with ⟨h₁,h₂⟩
  rcases abs_le.mp k with ⟨k₁,k₂⟩
  simp only [abs_le]
  constructor <;> constructor <;> linarith
end
end Xinghan.EmpiricalTariff

