import Mathlib

set_option autoImplicit false

namespace Xinghan.SquarefreeOdd

theorem singleton_low (x y z : ℝ) (hy : 1 < y) (hz : 1 < z)
    (hp : x*y*z ≤ 2/3) : x < 2/3 := by
  by_contra! hn
  have hf : 2/3 < x*y := by nlinarith
  nlinarith

theorem one_high (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 1/3 ≤ x*y*z) :
    2/3 < x ∨ 2/3 < y ∨ 2/3 < z := by
  by_contra! hn
  have hxy := mul_le_mul hn.1 hn.2.1 hy (by norm_num : (0:ℝ) ≤ 2/3)
  have hxyz := mul_le_mul hxy hn.2.2 hz (by norm_num : (0:ℝ) ≤ 2/3*(2/3))
  linarith

theorem test_classes (k h : ℕ) (hk : 1 ≤ k) (hu : k ≤ 3) (hh : h ≤ k)
    (hs : k = 1 → h = 0) (ht : k = 3 → 1 ≤ h) :
    let r := 7 - 4*(k:ℝ) + 2*(h:ℝ)
    r^2 ≤ 9 ∧ (r^2 = 9 ↔ (k = 1 ∨ (k = 2 ∧ h = 2) ∨ (k = 3 ∧ h = 1))) ∧
      (r^2 ≠ 9 → r^2 = 1) := by
  have h3 : h ≤ 3 := hh.trans hu
  interval_cases k <;> interval_cases h <;> norm_num at *

theorem short_test (u v : ℕ) (h : u+v ≤ 11) (he : (98:ℝ) ≤ 9*u+v) :
    u = 11 ∧ v = 0 := by
  have hn : (98:ℕ) ≤ 9*u+v := by exact_mod_cast he
  omega

noncomputable def den (a b c : ℝ) : ℝ := 16/a + 1/b + 4/c

theorem common_trial (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let d := den a b c
    let x := 12/(a*d)
    let y := 3/(b*d)
    let z := -6/(c*d)
    4*x+y-2*z = 3 ∧ a*x^2+b*y^2+c*z^2 = 9/d := by
  have hd : 0 < den a b c := by unfold den; positivity
  have hi : den a b c * a * b * c = 16*b*c+a*c+4*a*b := by
    unfold den
    field_simp
  dsimp only
  constructor
  · field_simp
    linear_combination -3 * hi
  · field_simp
    linear_combination -9 * hi

theorem trial_realized (x y z : ℝ) (h : 4*x+y-2*z = 3) :
    1+(x-1) = x ∧ 1+2*((y-1)/2) = y ∧ 1+2*(x-1)+(y-1)/2 = z := by
  constructor
  · ring
  constructor
  · ring
  linarith

theorem missing_class (a b c : ℝ) (h : a = 0 ∨ b = 0 ∨ c = 0) :
    ∃ x y z : ℝ, 4*x+y-2*z = 3 ∧ a*x^2+b*y^2+c*z^2 = 0 := by
  rcases h with h|h|h
  · exact ⟨3/4, 0, 0, by norm_num, by rw [h]; ring⟩
  · exact ⟨0, 3, 0, by norm_num, by rw [h]; ring⟩
  · exact ⟨0, 0, -3/2, by norm_num, by rw [h]; ring⟩

theorem shape_forced (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c = 11) (hn : den a b c ≤ 9/2) :
    a = 6 ∧ b = 2 ∧ c = 3 := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hsum : (a:ℝ)+b+c = 11 := by exact_mod_cast hs
  have haux : 36/((a:ℝ)+c) ≤ 16/a + 4/c := by
    field_simp
    nlinarith [sq_nonneg ((a:ℝ)-2*c)]
  unfold den at hn
  have hgoal : 36/((a:ℝ)+c) + 1/b ≤ 9/2 := by linarith
  have hval : (a:ℝ)+c = 11-b := by linarith
  field_simp at hgoal
  have hbe : b = 2 := by
    by_cases h : b = 1
    · subst b
      norm_num at hsum hgoal
      linarith
    by_contra hne
    have hl : 3 ≤ b := by omega
    have hl' : (3:ℝ) ≤ b := by exact_mod_cast hl
    nlinarith [congrArg (fun t : ℝ => t*b) hval]
  subst b
  norm_num at hsum hn
  field_simp at hn
  have he : (a:ℝ)= 2*c := by
    nlinarith [sq_nonneg ((a:ℝ)-2*c),
      congrArg (fun t : ℝ => t*a) hsum, congrArg (fun t : ℝ => t*c) hsum]
  have he' : a = 2*c := by exact_mod_cast he
  omega

theorem forced_value :
    4*(4/9:ℝ)+1/3-2*(-4/9) = 3 ∧
    6*(4/9:ℝ)^2+2*(1/3)^2+3*(-4/9)^2 = 2 := by norm_num

theorem move_one_high (u v : ℕ) (h : 1 ≤ u) (hu : u ≤ 2) (hv : v ≤ 3) :
    ∃ t : ℝ, (u:ℝ)*((1/3+t)^2-(1/3:ℝ)^2) +
      v*((-4/9+t)^2-(-4/9:ℝ)^2) < 0 := by
  refine ⟨if 4*v > 3*u then 1/100 else -1/100, ?_⟩
  interval_cases u <;> interval_cases v <;> norm_num

theorem twelve_identity (a b c d e f h k : ℝ) :
    2*(1+a)+(1+b)+(1+c)+2*(1+d)+(1+e)+(1+f)+2*(1+h+k)
      - (1+h+a+b) - (1+h+a+c) - (1+k+d+e) - (1+k+d+f) = 6 := by
  ring

theorem twelve_energy (a b c d e f u v w x y z : ℝ)
    (hid : 2*a+b+c+2*d+e+f+u+v-w-x-y-z = 6) :
    2 ≤ a^2+b^2+c^2+d^2+e^2+f^2+u^2+v^2+w^2+x^2+y^2+z^2 := by
  have he :
    a^2+b^2+c^2+d^2+e^2+f^2+u^2+v^2+w^2+x^2+y^2+z^2-2 =
    (a-2/3)^2+(b-1/3)^2+(c-1/3)^2+(d-2/3)^2+(e-1/3)^2+(f-1/3)^2+
    (u-1/3)^2+(v-1/3)^2+(w+1/3)^2+(x+1/3)^2+(y+1/3)^2+(z+1/3)^2 := by
    linear_combination 2/3*hid
  exact sub_nonneg.mp (by rw [he]; positivity)

end Xinghan.SquarefreeOdd

open Xinghan.SquarefreeOdd
#print axioms singleton_low
#print axioms one_high
#print axioms test_classes
#print axioms short_test
#print axioms common_trial
#print axioms trial_realized
#print axioms missing_class
#print axioms shape_forced
#print axioms forced_value
#print axioms move_one_high
#print axioms twelve_identity
#print axioms twelve_energy

