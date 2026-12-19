import FrontLower
namespace Xinghan.Front
open Finset Blue.Four

def plan (a b : ℚ) : Schedule :=
  fun i k => a * price k + (b/2) * ((offset k : ℚ) - unit i)

theorem flip_unit (i : Fin 27) : |(unit i:ℚ)| = 1 := by
  exact_mod_cast (per_unit i).1

theorem plan_stable (a b : ℚ) (hb : 0 ≤ b) : stable (plan a b) b := by
  intro k i j _ _
  have h : plan a b i k - plan a b j k = b/2*((unit j:ℚ)-unit i) := by
    unfold plan
    ring
  have hh := abs_sub (unit j:ℚ) (unit i:ℚ)
  rw [flip_unit,flip_unit] at hh
  rw [h,abs_mul,abs_of_nonneg (show 0 ≤ b/2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh hb]

theorem plan_row {a b : ℚ} (h : 59*a + 141*b = 1) (i : Fin 27) :
    evalRow i (plan a b i) = a * (unit i:ℚ) := by
  have hA : (59:ℚ) + ∑ k ∈ uses i, (price k:ℚ) = unit i := by
    have t : (59:ℤ) + ∑ k ∈ uses i, price k = unit i := by
      rw [uses,sum_filter]
      exact price_table i
    exact_mod_cast t
  have hB : (282:ℚ) + ∑ k ∈ uses i, ((offset k:ℚ)-unit i) = 0 := by
    exact_mod_cast adaptive_table i
  unfold evalRow plan
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [h,congrArg (a * ·) hA,congrArg (b * ·) hB]

theorem exact_front (e d : ℚ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (∃ w : Schedule, fit w e ∧ stable w d) ↔ 1 ≤ 59*e + 141*d := by
  constructor
  · rintro ⟨w,f,s⟩
    exact front_lower s f
  intro h
  let a := min e (1/59)
  let b := (1-59*a)/141
  have ha := min_le_left e (1/59)
  have hu := min_le_right e (1/59)
  have ha₀ : 0 ≤ a := le_min he (by norm_num)
  have hb : 0 ≤ b := by unfold b a; linarith
  have hb' : b ≤ d := by unfold b a; rcases min_choice e (1/59) with q|q <;> rw [q] <;> linarith
  have hi : 59*a + 141*b = 1 := by unfold b;ring
  refine ⟨plan a b,fun i => ?_,fun k i j hi hj => (plan_stable a b hb k i j hi hj).trans hb'⟩
  rw [plan_row hi,abs_mul,flip_unit,mul_one,abs_of_nonneg ha₀]
  exact ha

end Xinghan.Front
