import Mathlib

set_option autoImplicit false

namespace Xinghan.CubeCover

theorem split_small (q : ℝ) (q0 : 0 ≤ q) (hq : q ≤ 1/3) :
    q^2 + (1-q)/3 ≤ 1/3 := by
  nlinarith [mul_nonneg q0 (sub_nonneg.mpr hq)]

theorem sign_product (p r : ℝ) : 2*p*r ≤ (p+r)^2/2 := by
  nlinarith [sq_nonneg (p-r)]

theorem small_class (p r : ℝ) (h0 : 0 ≤ p+r) (h1 : p+r ≤ 2/3) :
    2*p*r ≤ (p+r)/3 := by
  nlinarith [sign_product p r, mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem zero_class (q r : ℝ) (hr : 0 ≤ r) (hq : 1/3 ≤ q)
    (h : q+r ≤ 2/3) : q^2 + 2*r*(1-q-r) ≤ 4/9 := by
  have hn : 0 ≤ (2/3-q-r)*(1/3-r) :=
    mul_nonneg (by linarith) (by linarith)
  have hs : 0 ≤ q*(2/3-q) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hn,hs]

theorem middle_class (p r s : ℝ) (hs : 1/9 ≤ s)
    (hs' : s ≤ 1/3) (h : p+r+s = 1) :
    2*p*r + s^2 ≤ 4/9 := by
  have hn : 0 ≤ (s-1/9)*(1/3-s) :=
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs')
  have he : p+r = 1-s := by linarith
  have hp := sign_product p r
  rw [he] at hp
  nlinarith only [hn,hp,hs]

theorem dominant_class (p r s : ℝ) (hs : s ≤ 1/9)
    (h : p+r+s = 1) (hr : r ≤ 1/3+s) :
    2*p*r+s^2 ≤ 4/9-3*s^2 := by
  have hn : 0 ≤ (1/3+s-r)*(2/3-2*s-r) :=
    mul_nonneg (by linarith) (by linarith)
  have he : p = 1-s-r := by linarith
  rw [he]
  nlinarith only [hn]

theorem triangle_positive (x y z : ℝ) (h : 3/4 < x+y+z)
    (hx : x ≤ 1/4) (hy : y ≤ 1/4) : 1/4 < z := by linarith

theorem triangle_negative (x y z a : ℝ) (ha : 0 ≤ a) (h : 3/4 < x+y+z)
    (hx : x ≤ -a) (hy : y ≤ -a) : a+1/4 < z := by linarith

theorem energy_from_excess (d t b e : ℝ)
    (d0 : 0 < d) (d1 : d ≤ 1) (ht : t^2 ≤ e) (hb : b ≤ e)
    (h : d ≤ 8*t + 128*b) : d^2/256 ≤ e := by
  by_cases hu : d ≤ 16*t
  · have hp : 0 ≤ (16*t-d)*(16*t+d) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,ht]
  · have hp : 0 ≤ d*(1-d) := mul_nonneg d0.le (by linarith)
    nlinarith only [hp,h,hb,hu]

theorem five_identity (a b c d e f : ℝ) :
    (1+a+b+c)+(1+d+e+f) - ((1+a+d)+(1+b+e)+(1+c+f)) = -1 := by
  ring

theorem five_energy (x y z u v : ℝ) (h : x+y-z-u-v = -1) :
    1/5 ≤ x^2+y^2+z^2+u^2+v^2 := by
  have hid :
      x^2+y^2+z^2+u^2+v^2 - 1/5 =
      (x+1/5)^2+(y+1/5)^2+(z-1/5)^2+(u-1/5)^2+(v-1/5)^2 := by
    linear_combination -2/5*h
  exact sub_nonneg.mp (by rw [hid]; positivity)

theorem fifty_upper (s : ℕ → ℝ) (h : ∀ i ∈ Finset.range 10, 1/5 ≤ s i) :
    2 ≤ ∑ i ∈ Finset.range 10, s i := by
  have hp := Finset.sum_le_sum h
  norm_num at hp
  exact hp

theorem fifty_lower (a b : ℕ) (h : a+b < 50) :
    (a:ℝ)*(1+2*(-2/5:ℝ))^2 + (b:ℝ)*(1+3*(-2/5:ℝ))^2 < 2 := by
  have hp : (a:ℝ)+b < 50 := by exact_mod_cast h
  linarith

theorem four_ninths_sharp :
    2*(2/3:ℝ)*(1/3) = 4/9 ∧
    (1+0+0+(-1:ℝ)) = 0 ∧ (1+0+(-1:ℝ)) = 0 := by norm_num

end Xinghan.CubeCover

open Xinghan.CubeCover
#print axioms split_small
#print axioms sign_product
#print axioms small_class
#print axioms zero_class
#print axioms middle_class
#print axioms dominant_class
#print axioms triangle_positive
#print axioms triangle_negative
#print axioms energy_from_excess
#print axioms five_identity
#print axioms five_energy
#print axioms fifty_upper
#print axioms fifty_lower
#print axioms four_ninths_sharp

