import Mathlib
namespace Xinghan.Narrow
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def single (e x : ℝ) := 1/3 + 2*x + 2*max x 0 - if x ≤ 0 then e else 0
def joint (e x y : ℝ) := 2*max (x+y) 0 + 2*max (x+y-1/6) 0 -
  if x ≤ 0 ∧ y ≤ 0 then e else 0
def pairWeight (e x y : ℝ) := joint e x y - single e x - single e y + 1
def read3 (e x y z : ℝ) := 1 + joint e x y + joint e x z + joint e y z -
  single e x - single e y - single e z

theorem compatible {e x y : ℝ} (hx : x ≤ 1/6) (hy : y ≤ 1/6) (h : 1/6 < x+y) :
    pairWeight e x y = 0 := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  simp only [pairWeight, joint, single, not_le.mpr px, not_le.mpr py, false_and, ite_false,
    max_eq_left px.le, max_eq_left py.le, max_eq_left (show 0 ≤ x+y by linarith),
    max_eq_left (show 0 ≤ x+y-1/6 by linarith)]
  ring

theorem pair_bound {e x y : ℝ} (he : 0 ≤ e) (h : x+y ≤ 0) :
    |joint e x y| ≤ e := by
  rw [joint, max_eq_right h, max_eq_right (by linarith : x+y-1/6 ≤ 0)]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem read3_formula (e x y z : ℝ) :
    1 + (single e x-1) + (single e y-1) + (single e z-1) +
      pairWeight e x y + pairWeight e x z + pairWeight e y z = read3 e x y z := by
  unfold pairWeight read3
  ring

theorem triangle_clip {e x y z : ℝ} (he : e ≤ 1/12) (hmin : -(1/6) ≤ x)
    (hx : x ≤ 0) (hy : 0 < y) (hyz : y ≤ z) (hz : z ≤ 1/6)
    (hp : 0 < x+y+z) (hl : x+y+z ≤ e) :
    max (x+y) 0 + max (x+z) 0 + max (y+z-1/6) 0 ≤ x+y+z := by
  simp only [max_def]
  split_ifs <;> linarith

theorem triple_bound {e x y z : ℝ} (he : e ≤ 1/12) (hmin : -(1/6) ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ 1/6)
    (hp : 0 < x+y+z) (hl : x+y+z ≤ e) : |read3 e x y z| ≤ e := by
  have pz : 0 < z := by linarith
  by_cases hy : y ≤ 0
  · have hx : x ≤ 0 := hxy.trans hy
    simp only [read3, joint, single, hx, hy, not_le.mpr pz, and_self, and_false, ite_true,
      ite_false, max_eq_right hx, max_eq_right hy, max_eq_left pz.le,
      max_eq_right (show x+y ≤ 0 by linarith), max_eq_right (show x+y-1/6 ≤ 0 by linarith),
      max_eq_right (show x+z-1/6 ≤ 0 by linarith), max_eq_right (show y+z-1/6 ≤ 0 by linarith),
      max_eq_left (show 0 ≤ x+z by linarith), max_eq_left (show 0 ≤ y+z by linarith)]
    rw [abs_le]
    constructor <;> linarith
  have py := lt_of_not_ge hy
  by_cases hx : x ≤ 0
  · have clip := triangle_clip he hmin hx py hyz hz hp hl
    have h1 := le_max_right (x+y) (0:ℝ)
    have h2 := le_max_right (x+z) (0:ℝ)
    have h3 := le_max_right (y+z-1/6) (0:ℝ)
    simp only [read3, joint, single, hx, hy, not_le.mpr pz, and_false, ite_true,
      ite_false, max_eq_right hx, max_eq_left py.le, max_eq_left pz.le,
      max_eq_right (show x+y-1/6 ≤ 0 by linarith), max_eq_right (show x+z-1/6 ≤ 0 by linarith),
      max_eq_left (show 0 ≤ y+z by linarith)]
    rw [abs_le]
    constructor <;> linarith
  have px := lt_of_not_ge hx
  simp only [read3, joint, single, hx, hy, not_le.mpr pz, false_and, ite_false,
    max_eq_left px.le, max_eq_left py.le, max_eq_left pz.le,
    max_eq_left (show 0 ≤ x+y by linarith), max_eq_left (show 0 ≤ x+z by linarith),
    max_eq_left (show 0 ≤ y+z by linarith), max_eq_right (show x+y-1/6 ≤ 0 by linarith),
    max_eq_right (show x+z-1/6 ≤ 0 by linarith), max_eq_right (show y+z-1/6 ≤ 0 by linarith)]
  rw [abs_le]
  constructor <;> linarith

theorem rows_needed {ι : Type*} (s : Finset ι) (f : ι → ℝ) {e : ℝ}
    (he : 0 < e) (h : ∀ i ∈ s, |f i| ≤ e) (lower : 2 ≤ ∑ i ∈ s, (f i)^2) :
    2 / e^2 ≤ s.card := by
  rw [div_le_iff₀ (by positivity : 0 < e^2)]
  calc
    2 ≤ ∑ i ∈ s, (f i)^2 := lower
    _ ≤ ∑ _i ∈ s, e^2 := by
      apply sum_le_sum
      intro i hi
      rw [← sq_abs (f i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
    _ = s.card * e^2 := by simp
end
end Xinghan.Narrow

