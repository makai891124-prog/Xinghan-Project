import Mathlib

namespace Xinghan.Star
open Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def defect (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) :=
  S * (V.transpose * V - 1) * S

def globalG (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) :=
  1 + V * S * V.transpose + F

omit [DecidableEq ι] in
theorem square (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (hs : S.transpose = S) :
    (V*S).transpose * (V*S) = S*S + defect V S := by
  unfold defect
  rw [Matrix.transpose_mul,hs,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  abel

theorem intertwine (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) :
    globalG V S F * (V*S) - V*S*(1+S) = V * defect V S + F * (V*S) := by
  unfold globalG defect
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc]
  abel

omit [Fintype ι] [DecidableEq κ] in
theorem split (V : Matrix ι κ ℝ) (S : Matrix κ κ ℝ) (F : Matrix ι ι ℝ) :
    globalG V S F - 1 = V * S * V.transpose + F := by
  unfold globalG
  abel

theorem coordinates (U : Matrix ι ι ℝ) (W : Matrix κ κ ℝ)
    (T E : Matrix ι κ ℝ) (G : Matrix ι ι ℝ) (H : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ)
    (hu : U*G = diagonal a * U) (hw : H*W = W * diagonal b) (he : G*T-T*H=E)
    (i : ι) (j : κ) :
    (a i - b j) * (U*T*W) i j = (U*E*W) i j := by
  have h : U * E * W = diagonal a * (U*T*W) - (U*T*W) * diagonal b := by
    rw [← he,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc U G,hu]
    simp only [Matrix.mul_assoc,hw]
  rw [h,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem transfer_lower (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 1/2 ≤ Real.sqrt 2 * Real.sqrt u + Real.sqrt v) :
    1/16 ≤ u + v := by
  have r : (Real.sqrt 2 * Real.sqrt u)^2 = 2*u := by
    rw [mul_pow, Real.sq_sqrt hu,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have a := Real.sq_sqrt hv
  have h' := sq_le_sq' (show -(Real.sqrt 2 * Real.sqrt u + Real.sqrt v) ≤ (1:ℝ)/2 by
    have : 0 ≤ Real.sqrt 2 * Real.sqrt u + Real.sqrt v := by positivity
    linarith) h
  nlinarith [sq_nonneg (Real.sqrt 2 * Real.sqrt u - Real.sqrt v)]

theorem reverse_lower (t a e : ℝ) (h : 1/4 ≤ a) (he : a ≤ t + e) :
    1/8 ≤ t + 2 * e^2 := by nlinarith [sq_nonneg (e-1/4)]
end
end Xinghan.Star
