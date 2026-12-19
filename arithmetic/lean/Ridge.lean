import Mathlib
namespace Xinghan.Ridge
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable (X J : Finset ℕ) (v : ℕ → ℕ → ℝ) (r : ℕ → ℝ)

def readout (a : ℕ → ℝ) (x : ℕ) : ℝ := r x - ∑ j ∈ J, a j * v j x

def score (a : ℕ → ℝ) : ℝ := ∑ x ∈ X, readout J v r a x ^ 2
def fee (m a : ℕ → ℝ) : ℝ := ∑ j ∈ J, m j * a j ^ 2
def response (y : ℕ → ℝ) (j : ℕ) : ℝ := ∑ x ∈ X, y x * v j x

theorem exchange (a y : ℕ → ℝ) :
    ∑ x ∈ X, y x * readout J v r a x =
    (∑ x ∈ X, y x * r x) - ∑ j ∈ J, a j * response X v y j := by
  unfold readout response
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

theorem certificate (m a y : ℕ → ℝ) (t : ℝ) (ht : 0 < t) (hm : ∀ j ∈ J, 0 < m j) :
    2 * (∑ x ∈ X, y x * r x) - (∑ x ∈ X, y x^2) -
    t * (∑ j ∈ J, (response X v y j)^2 / m j) ≤
      score X J v r a + fee J m a / t := by
  have h : 2 * (∑ x ∈ X, y x * readout J v r a x) - (∑ x ∈ X, y x^2) ≤
      score X J v r a := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    nlinarith [sq_nonneg (y x - readout J v r a x)]
  have k : 2 * (∑ j ∈ J, a j * response X v y j) -
      t * (∑ j ∈ J, (response X v y j)^2 / m j) ≤ fee J m a / t := by
    unfold fee
    rw [mul_sum,mul_sum,← sum_sub_distrib,sum_div]
    apply sum_le_sum
    intro j hj
    have mj := hm j hj
    field_simp
    nlinarith [sq_nonneg (m j * a j - t * response X v y j)]
  rw [exchange X J v r a y] at h
  linarith

theorem exact_value (m a y : ℕ → ℝ) (t : ℝ) (ht : 0 < t) (hm : ∀ j ∈ J, 0 < m j)
    (hy : ∀ x ∈ X, readout J v r a x = y x)
    (ha : ∀ j ∈ J, m j * a j = t * response X v y j) :
    (score X J v r a + fee J m a / t = ∑ x ∈ X, y x * r x) ∧
    ∀ b, score X J v r a + fee J m a / t ≤ score X J v r b + fee J m b / t := by
  have p : score X J v r a = ∑ x ∈ X, y x^2 := by
    exact sum_congr rfl fun x hx => by rw [hy x hx]
  have k : (∑ x ∈ X, y x * readout J v r a x) = ∑ x ∈ X, y x^2 := by
    exact sum_congr rfl fun x hx => by rw [hy x hx,pow_two]
  rw [exchange X J v r a y] at k
  have h : fee J m a / t = ∑ j ∈ J, a j * response X v y j := by
    unfold fee
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    field_simp
    linear_combination a j * ha j hj
  have hh : t * (∑ j ∈ J, (response X v y j)^2 / m j) = fee J m a / t := by
    rw [h,mul_sum]
    apply sum_congr rfl
    intro j hj
    have mj := hm j hj
    field_simp
    linear_combination -(response X v y j) * ha j hj
  refine ⟨by linarith, fun b => ?_⟩
  linarith only [p,k,h,hh,certificate X J v r m b y t ht hm]

theorem box_minimum (a : ℕ → ℝ) (k : ℕ) (hk : k ∈ J)
    (zero : ∀ j ∈ J, j ≠ k → response X v (readout J v r a) j = 0)
    (upper : a k = 1) (sgn : 0 < response X v (readout J v r a) k)
    (b : ℕ → ℝ) (bd : b k ≤ 1) :
    score X J v r a ≤ score X J v r b := by
  let y := readout J v r a
  have h (u : ℕ → ℝ) : ∑ x ∈ X, y x * readout J v r u x =
    (∑ x ∈ X, y x * r x) - u k * response X v y k := by
    rw [exchange]
    congr 1
    exact sum_eq_single_of_mem k hk (fun j hj ne => by rw [show response X v y j = 0 from zero j hj ne,mul_zero])
  have ha : score X J v r a = (∑ x ∈ X, y x * r x) - response X v y k := by
    have := h a
    rw [upper, one_mul] at this
    simpa only [score, y, pow_two] using this
  have u : 2 * (∑ x ∈ X, y x * readout J v r b x) - score X J v r a ≤
      score X J v r b := by
    unfold score
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    dsimp [y]
    nlinarith [sq_nonneg (readout J v r a x - readout J v r b x)]
  have hn : 0 ≤ (1-b k)*response X v y k := mul_nonneg (sub_nonneg.mpr bd) sgn.le
  rw [h b] at u
  linarith only [ha,u,hn]

theorem price_escape (R E C t δ : ℝ) (ht : 0 < t) (h : R ≤ E + C / t)
    (low : E < δ) : t * (R - δ) < C := by
  rw [mul_comm,← lt_div_iff₀ ht]
  linarith

end
end Xinghan.Ridge
