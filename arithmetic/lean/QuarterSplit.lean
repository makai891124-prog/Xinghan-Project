import Mathlib

namespace Xinghan.QuarterSplit
open Finset
noncomputable section

theorem margin {d e : ℝ} (hd : d ≤ 0.25027) (he : e ≤ 0.25027) :
    d + e + 0.00004 ≤ 0.50058 ∧ d - 0.001 + e + 0.00004 < 0.5 := by
  constructor <;> linarith

theorem box {u t U T m : ℝ} (hu : 0.0445 ≤ u) (hu' : u ≤ 0.045)
    (ht : 0.0675 ≤ t) (ht' : t ≤ 0.070)
    (a : u + 0.000005 ≤ U) (b : U ≤ u + 0.00003)
    (c : t + 0.000005 ≤ T) (d : T ≤ t + 0.00003)
    (hm : m ≤ 0.50058) :
    40 * 0.0007 < U ∧ U < 1/20 - 7 * 0.0007 ∧
    1/10 + 12 * 0.0007 - U < T ∧ T < 1/10 - 4 * 0.0007 - 3/5 * U ∧
    m - u - t < 0.5007 - U - T ∧ u < U ∧ t < T := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem keep {d e : ℝ} (hd : d ≤ 0.25027) (he : d - e ≥ 0.001) :
    e < 0.2495 := by linarith

variable {ι : Type*}

def gram (U : Finset ι) (w f g : ι → ℝ) := ∑ i ∈ U, w i * (f i * g i)

theorem expand (U : Finset ι) (w a b : ι → ℝ) :
    gram U w (a+b) (a+b) = gram U w a a + 2 * gram U w a b + gram U w b b := by
  unfold gram
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [Pi.add_apply]
  ring

variable {κ : Type*}

theorem assemble (U : Finset ι) (V : Finset κ) (w a b : ι → ℝ) (p c d : κ → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ gram V p c c) (hd : 0 ≤ gram V p d d)
    (orth : gram V p c d = 0)
    (h0 : |gram U w a a - gram V p c c| ≤ ε/3 * gram V p c c)
    (h1 : |gram U w a b| ≤ ε/3 * (gram V p c c + gram V p d d)/2)
    (h2 : |gram U w b b - gram V p d d| ≤ ε/3 * gram V p d d) :
    |gram U w (a+b) (a+b) - gram V p (c+d) (c+d)| ≤
        ε * gram V p (c+d) (c+d) := by
  rw [expand,expand,orth]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h0
  obtain ⟨h₃,h₄⟩ := abs_le.mp h1
  obtain ⟨h₅,h₆⟩ := abs_le.mp h2
  apply abs_le.mpr
  have hpos := add_nonneg (mul_nonneg he hc) (mul_nonneg he hd)
  constructor <;> linarith

theorem abs_schur (U : Finset ι) (g v : ι → ℝ) (M : ι → ι → ℝ)
    {B : ℝ} (symm : ∀ i j, M i j = M j i)
    (rows : ∀ i ∈ U, ∑ j ∈ U, |M i j| ≤ B*g i) :
    |∑ i ∈ U, ∑ j ∈ U, M i j * v i * v j| ≤ B * ∑ i ∈ U, g i * (v i)^2 := by
  have diag : ∑ i ∈ U, ∑ j ∈ U, |M i j| * v i ^ 2 ≤
        B * ∑ i ∈ U, g i * (v i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rows i hi) (sq_nonneg _)
  have swap : ∑ i ∈ U, ∑ j ∈ U, |M i j| * v j ^ 2 =
        ∑ i ∈ U, ∑ j ∈ U, |M i j| * v i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [symm j i]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, (|M i j| * v i ^ 2 + |M i j| * v j ^ 2) / 2 := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul,abs_mul]
      have h := mul_nonneg (abs_nonneg (M i j)) (sq_nonneg (|v i| - |v j|))
      rw [sub_sq,sq_abs,sq_abs] at h
      linarith
    _ ≤ _ := by
      simp_rw [← sum_div, sum_add_distrib]
      linarith

theorem gap {P G M E Z lo hi : ℝ} (hp : 0 < P) (hg : 0 < G) (hm : G < M)
    (lower : P / G - lo ≤ E + Z) (upper : Z ≤ P / M + hi)
    (loss : lo + hi < P * (M - G) / (G*M)) : 0 < E := by
  have mp := hg.trans hm
  have e : P / G - P / M = P * (M - G) / (G*M) := by field_simp
  linarith

end
end Xinghan.QuarterSplit

