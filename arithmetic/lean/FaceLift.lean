import Mathlib

namespace Xinghan.FaceLift
open Finset
set_option maxHeartbeats 1500000

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def readout (y f : I → ℝ) : ℝ := ∑ i, y i * f i
noncomputable def power (f : I → ℝ) : ℝ := ∑ i, f i ^ 2

theorem collapse (d q p : ℝ) (v : 5*q = 4*p) (e : 2*d = 45*q-24*p) :
    d - 15*q + 6*p = 0 := by linarith

theorem mass (d q p : ℝ) (u : p=1) (v : 5*(4*q)=4*(5*p))
    (e : 3*d=15*(6*q)-6*(10*p)) : d = 10 ∧ q=1 := by
  constructor <;> linarith

theorem evaluate (y : I → ℝ) (B : I → J → ℝ) (w : J → ℝ) :
    readout y (fun i => 1 + ∑ j, B i j * w j) =
      (∑ i, y i) + ∑ j, (∑ i, y i*B i j)*w j := by
  unfold readout
  simp only [mul_add,mul_one,mul_sum,sum_add_distrib]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => y i*(B i j*w j))]
  simp only [sum_mul,mul_assoc]

theorem moment_cancel (y : I → ℝ) (B : I → J → ℝ) (w : J → ℝ)
    (m : ∑ i, y i = 1) (z : ∀ j, ∑ i, y i*B i j = 0) :
    readout y (fun i => 1 + ∑ j, B i j * w j) = 1 := by
  simp only [evaluate,m,z,zero_mul,sum_const_zero,add_zero]

theorem sq (y f : I → ℝ) (a : ℝ) :
    2*a*readout y f - a^2*power y ≤ power f := by
  unfold readout power
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => by linarith [sq_nonneg (f i - a*y i)]

theorem combined (d q p x y z : ℝ)
    (v : 5*q=4*p) (s : 2*d=45*q-24*p) (e : x=15*y-6*z) :
    (10+d+x)-15*(1+q+y)+6*(1+p+z)=1 := by
  linarith [collapse d q p v s]

theorem bound (y f : I → ℝ) (m : readout y f = 1)
    (h : power y ≤ 1/2) : 2 ≤ power f := by
  linarith [sq y f 2]

theorem triangle_frame (a b c : ℝ) :
    (a+b+c)^2 = (a^2+b^2+c^2) + (2*a*b + 2*a*c + 2*b*c) := by ring

theorem spectral_loss (diag cross : ℝ) (b : -diag * 2/5 ≤ cross) :
    diag / 5 ≤ diag + 2*cross := by linarith

theorem pair_error (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]

theorem diagonaldom (R : I → I → ℝ) (x : I → ℝ) (sym : ∀ i j, R i j=R j i)
    (a : ∀ i, ∑ j, |R i j| ≤ 1) :
    0 ≤ power x + ∑ i, ∑ j, R i j * x i * x j := by
  have e : (∑ i, ∑ j, |R i j| * (x i)^2) ≤ power x := by
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right (a i) (sq_nonneg (x i))]
  have g : (∑ i, ∑ j, |R i j| * (x j)^2) ≤ power x := by
    rw [sum_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [sym i j])) e
  have p : 0 ≤ (∑ i, ∑ j, (|R i j| * (x i)^2 + |R i j| * (x j)^2 + 2*(R i j*x i*x j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    have t := mul_le_mul_of_nonneg_left (pair_error (x i) (x j)) (abs_nonneg (R i j))
    have s := neg_le_abs (R i j*(x i*x j))
    rw [abs_mul] at s
    linarith
  simp only [sum_add_distrib,← mul_sum] at p
  linarith

theorem three_levels {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (u f : A → ℝ) (v g : B → ℝ) (w k : C → ℝ) (d q p x y z : ℝ)
    (hs : 5*q=4*p) (ht : 2*d=45*q-24*p) (hp : x=15*y-6*z)
    (a : readout u f = 10 + d + x) (b : readout v g = 1 + q + y)
    (c : readout w k = 1 + p + z) (low : power u + 225*power v + 36*power w ≤ 1/2) :
    2 ≤ power f + power g + power k := by
  linarith [combined d q p x y z hs ht hp, sq u f 2, sq v g (-30), sq w k 12]

theorem minrows (n : ℕ) (h : (31:ℝ)^2 ≤ (n:ℝ)*(1/2)) : 1922 ≤ n := by
  exact_mod_cast (show (1922:ℝ) ≤ n by linarith)

end Xinghan.FaceLift

