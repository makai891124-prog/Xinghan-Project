import FaceLift

namespace Xinghan.FaceCost
set_option maxHeartbeats 1000000

theorem flat :
    let a : ℝ := -14/31
    let b : ℝ := 4/31
    1+3*a+3*b=1/31 ∧ 1+4*a+6*b = -1/31 ∧ 1+5*a+10*b = 1/31 := by
  norm_num

theorem tilt (t : ℝ) :
    let a : ℝ := (1-t)*(-1/2)+t*(-1/5)
    let b : ℝ := (1-t)/6
    1+3*a+3*b=2*t/5 ∧ 1+4*a+6*b=t/5 ∧ 1+5*a+10*b=(1-t)/6 := by
  dsimp
  refine ⟨by ring,by ring,by ring⟩

theorem limit72 (d q p : ℝ) (hd : 0 ≤ d) (hq : 0 ≤ q) (hp : p ≤ 72) :
    ∃ t : ℝ, d*(2*t/5)^2 + q*(t/5)^2 + p*((1-t)/6)^2 < 2 := by
  let t : ℝ := 1/(1+d+q)
  have pos : 0 < t := by unfold t; positivity
  have e : (1+d+q)*t=1 := by
    unfold t
    field_simp
  have m : t ≤ 1 := by nlinarith
  refine ⟨t,?_⟩
  have u := mul_le_mul_of_nonneg_right hp (sq_nonneg ((1-t)/6))
  have v := mul_le_mul_of_nonneg_right (show 4*d+q ≤ 25*(1+d+q) by linarith) (sq_nonneg t)
  linarith [congrArg (fun x : ℝ => x*t) e, mul_le_mul_of_nonneg_right m pos.le]

theorem critical :
    (1/2:ℝ) - 36/73 = 1/146 ∧ (1/2:ℝ) - 36/72 = 0 := by norm_num

theorem witness (d q : ℝ) (hd : |d| ≤ 545/1000) (hq : |q| ≤ 19/1000) :
    d^2+225*q^2+36/2000 < 2/5 := by
  have e := sq_le_sq.mpr (show |d| ≤ |(545/1000:ℝ)| by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 545/1000)]; exact hd)
  have g := sq_le_sq.mpr (show |q| ≤ |(19/1000:ℝ)| by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 19/1000)]; exact hq)
  linarith

end Xinghan.FaceCost

