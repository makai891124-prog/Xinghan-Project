import FaceTransfer

namespace Xinghan.Contrast

theorem mean_barrier (J L M B K E : ℝ)
    (mp : 0 < M) (bp : 0 ≤ B) (kp : 0 < K) (j : 0 ≤ J)
    (control : M * L^2 ≤ B * J)
    (energy : K*J + M * (1+L)^2 ≤ K*E) :
    M ≤ (B+K) * E := by
  have h : 0 ≤ B + K := by linarith
  have u := mul_le_mul_of_nonneg_left energy h
  have v := mul_le_mul_of_nonneg_left control kp.le
  by_cases bm : B = 0
  · subst B
    have l : L = 0 := by
      by_contra q
      have := mul_pos mp (sq_pos_of_ne_zero q)
      linarith
    subst L; nlinarith [mul_nonneg kp.le j]
  · have bp' : 0 < B := lt_of_le_of_ne bp (Ne.symm bm)
    apply le_of_mul_le_mul_left _ (mul_pos kp bp')
    have hs := mul_nonneg mp.le (sq_nonneg (B + (B+K)*L))
    have ub := mul_le_mul_of_nonneg_right u bp
    have vb := mul_le_mul_of_nonneg_left v h
    linarith

theorem enough (J L M B K E : ℝ)
    (mp : 0 < M) (bp : 0 ≤ B) (kp : 0 < K) (j : 0 ≤ J)
    (control : M * L^2 ≤ B * J)
    (energy : K*J + M * (1+L)^2 ≤ K*E)
    (budget : 2 * (B+K) ≤ M) : 2 ≤ E := by
  apply le_of_mul_le_mul_right _ (show 0 < B + K by linarith)
  linarith [mean_barrier J L M B K E mp bp kp j control energy]

theorem vanish (J L M K : ℝ)
    (zero : J = 0) (nz : L ≠ 0) :
    let t := -1/L
    t^2*J + M*(1+t*L)^2/K = 0 := by
  have : -1/L*L = -1 := div_mul_cancel₀ _ nz
  dsimp
  rw [zero,this]
  ring

end Xinghan.Contrast

