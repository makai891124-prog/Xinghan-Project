import Mathlib
namespace Xinghan.Voltage
open Finset
variable {V I : Type*}

/-- Parallel edges have separate indices in the physical row set. -/
def diss (R : Finset I) (x y : I → V) (f : V → ℚ) : ℚ :=
  ∑ i ∈ R, (f (x i) - f (y i))^2

open scoped Classical in
noncomputable def boundary (R : Finset I) (x y : I → V) (U : V → Prop) :=
  R.filter fun i => ¬ (U (x i) ↔ U (y i))

def robust (R : Finset I) (x y : I → V) (s t : V) (C : ℚ) :=
  ∀ U : V → Prop, U s → ¬ U t → C ≤ ((boundary R x y U).card : ℚ)

theorem clip {a b u z : ℚ} (ha : a ≤ u ∨ a = z) (hb : b ≤ u ∨ b = z)
    (hu : u < z) :
    (min a u - min b u)^2 + (if ¬ (u < a ↔ u < b) then (z-u)^2 else 0)
      ≤ (a-b)^2 := by
  rcases ha with ha | rfl <;> rcases hb with hb | hb
  · simp [min_eq_left ha,min_eq_left hb,ha.not_gt,hb.not_gt]
  · subst b
    simp only [min_eq_left ha,min_eq_right hu.le,ha.not_gt,hu]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hu.le)]
  · simp only [min_eq_left hb,min_eq_right hu.le,hb.not_gt,hu]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu.le)]
  · simp [hb]

theorem combine {C e e' k z u : ℚ} (hc : 0 ≤ C) (hk : 0 ≤ k)
    (he : e' + C * (z-u)^2 ≤ e) (he' : 0 ≤ e')
    (h : C*u^2 ≤ k*e') : C*z^2 ≤ (k+1)*e := by
  rcases hk.eq_or_lt with eq|lt
  · rw [← eq,zero_mul] at h
    rw [← eq,zero_add,one_mul]
    have ht : C = 0 ∨ u = 0 := by
      by_cases hh : C = 0
      · exact Or.inl hh
      right
      by_contra hn
      exact (mul_pos (lt_of_le_of_ne hc (Ne.symm hh)) (sq_pos_of_ne_zero hn)).not_ge h
    rcases ht with rfl|rfl <;> norm_num at * <;> linarith
  apply le_of_mul_le_mul_left _ lt
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ k*(k+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left h (show 0 ≤ k+1 by positivity)
  have h₃ := mul_nonneg hc (sq_nonneg (u-k*(z-u)))
  linarith only [h₁,h₂,h₃]

theorem energy_step {R : Finset I} {x y : I → V} {s t : V} {C : ℚ}
    (h : robust R x y s t C) {f : V → ℚ} {z u : ℚ}
    (hz : f s = z) (ht : f t = 0) (hu : u < z) (hn : 0 ≤ u)
    (hx : ∀ i ∈ R, f (x i) ≤ u ∨ f (x i) = z)
    (hy : ∀ i ∈ R, f (y i) ≤ u ∨ f (y i) = z) :
    diss R x y (fun v => min (f v) u) + C*(z-u)^2 ≤ diss R x y f := by
  classical
  have hcut := h (fun v => u < f v) (by simpa [hz] using hu) (by simpa [ht] using hn)
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcut (sq_nonneg _)))
  simp only [diss,← nsmul_eq_mul,← sum_const,boundary,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun i hi => clip (hx i hi) (hy i hi) hu

end Xinghan.Voltage
