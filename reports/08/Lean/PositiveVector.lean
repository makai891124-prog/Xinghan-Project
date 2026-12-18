import MarkovCore

noncomputable section
namespace Seventh

/-- An elementary positive eigenvector for a two-state operator, including
the two boundary cases in which one diagonal entry is zero. -/
theorem positive_vector {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 ≤ D) :
    ∃ L a b : ℝ, 0 < L ∧ 0 < a ∧ 0 < b ∧ A*a + B*b = L*a ∧ C*a + D*b = L*b := by
  let t := Real.sqrt ((A-D)^2+4*B*C)
  have ht : t^2 = (A-D)^2+4*B*C := Real.sq_sqrt (by positivity)
  have hn : 0 ≤ t := Real.sqrt_nonneg _
  have hd : 0 < 4*B*C := by positivity
  have hbig : A-D < t := by nlinarith
  refine ⟨(A+D+t)/2,2*B,D-A+t,?_,by positivity,by linarith,by ring,?_⟩
  · have : 0 < t := by nlinarith [sq_nonneg (A-D)]
    positivity
  · linear_combination -ht/2

theorem growth_vector {p q r s : ℝ} (hp : 0 ≤ p) (hP : p < 1)
    (hq : 0 ≤ q) (hQ : q < 1) (hr : 0 < r) (ht : 0 < s) :
    ∃ L a b : ℝ, 0 < L ∧ 0 < a ∧ 0 < b ∧
      r*(p*a+(1-p)*b)=L*a ∧ s*((1-q)*a+q*b)=L*b := by
  obtain ⟨L,a,b,hL,ha,hb,h₁,h₂⟩ := positive_vector (mul_nonneg hr.le hp)
    (mul_pos hr (sub_pos.mpr hP)) (mul_pos ht (sub_pos.mpr hQ)) (mul_nonneg ht.le hq)
  exact ⟨L,a,b,hL,ha,hb,by simpa only [mul_add,← mul_assoc] using h₁,
    by simpa only [mul_add,← mul_assoc] using h₂⟩

end Seventh
