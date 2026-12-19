import Least

namespace Xinghan.Least
open Finset
variable {ι κ : Type*} (R : Finset ι) (C : Finset κ) (A : ι → κ → ℚ)
    (m : ι → ℚ)

/-- The threshold comparison is an exact homogeneous PSD question.
The zero homogenizing coordinate requires nonnegative row counts. -/
theorem homogeneous (b : ℚ) (hm : ∀ i ∈ R, 0 ≤ m i) :
    (∀ w : κ → ℚ, b ≤ ∑ i ∈ R, m i * (line C A w i)^2) ↔
      ∀ (t : ℚ) (w : κ → ℚ),
        b*t^2 ≤ ∑ i ∈ R, m i * (t + ∑ k ∈ C, A i k*w k)^2 := by
  constructor
  · intro h t w
    by_cases he : t = 0
    · rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact sum_nonneg fun i hi => mul_nonneg (hm i hi) (sq_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_right (h (fun k => w k / t)) (sq_nonneg t)) ?_
    rw [sum_mul]
    refine sum_le_sum fun i _ => le_of_eq ?_
    rw [mul_assoc,← mul_pow,line,add_mul,one_mul,sum_mul]
    simp_rw [mul_assoc,div_mul_cancel₀ _ he]
  · intro h w
    simpa [line] using h 1 w

/-- The scalar elimination used by an exact Schur complement test. -/
theorem pivot {a : ℚ} (ha : 0 < a) (b c : ℚ) :
    (∀ x : ℚ, 0 ≤ a*x^2 + 2*b*x + c) ↔ 0 ≤ a*c - b^2 := by
  have e (x : ℚ) :
      a*(a*x^2+2*b*x+c) = (a*x+b)^2+(a*c-b^2) := by ring
  constructor
  · intro h
    have hh := mul_nonneg ha.le (h (-b/a))
    rw [e,show a*(-b/a)+b=0 by field_simp;ring] at hh
    simpa using hh
  · intro h x
    apply nonneg_of_mul_nonneg_right _ ha
    rw [e];exact add_nonneg (sq_nonneg _) h

theorem zero_pivot (b c : ℚ) :
    (∀ x : ℚ, 0 ≤ 2*b*x + c) ↔ b=0 ∧ 0 ≤ c := by
  constructor
  · intro h
    refine ⟨?_,by simpa using h 0⟩
    by_contra hb
    have hv := h ((-c-1)/(2*b))
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hb : (2:ℚ)*b ≠ 0)] at hv
    linarith
  · rintro ⟨rfl,h⟩ x
    simpa using h

end Xinghan.Least
