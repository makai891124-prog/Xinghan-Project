import Mathlib

namespace Xinghan.Packets
open Finset

variable {ι κ : Type*}

/-- Polarization on the directions b*f + a*g and b*f - a*g. -/
theorem pair_midpoint (a b r c u v m : ℝ) (ha : 0 < a) (hb : 0 < b)
    (psd : 0 ≤ b^2*u + a^2*v + 2*a*b*m)
    (cap : b^2*u + a^2*v - 2*a*b*m ≤ 2*r*(2*a^2*b^2-2*a*b*c)) :
    r*c-r*(a*b) ≤ m := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*a*b)
  linarith only [psd,cap]

noncomputable def quad (s : Finset ι) (M : ι → ι → ℝ) (x : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, M i j * (x i * x j)

noncomputable def gram (t : Finset κ) (Y : ι → κ → ℝ) (i j : ι) :=
  ∑ l ∈ t, Y i l * Y j l

theorem lift_psd (s : Finset ι) (t : Finset κ) (E : ι → ι → ℝ)
    (Y : ι → κ → ℝ) (d : ι → ℝ)
    (h : ∀ x, 0 ≤ quad s E x + ∑ i ∈ s, d i * (x i)^2) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, E i j * gram t Y i j) +
        ∑ i ∈ s, d i * gram t Y i i := by
  have h' := sum_nonneg (s := t) fun l _ => h (fun i => Y i l)
  rw [sum_add_distrib] at h'
  apply le_trans h'
  apply le_of_eq
  apply congrArg₂ (· + ·)
  · unfold quad
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [gram,mul_sum]
    exact sum_comm
  · rw [sum_comm]
    simp only [gram, mul_sum, sq]

theorem signed_budget (s : Finset ι) (t : Finset κ) (R E : ι → ι → ℝ)
    (Y : ι → κ → ℝ) (d w x z : ι → ℝ)
    (rad : quad s R x ≤ ∑ i ∈ s, w i * (x i)^2)
    (psd : ∀ y, 0 ≤ quad s E y + ∑ i ∈ s, (d i-w i) * (y i)^2)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, w i ≤ d i)
    (hx : ∀ i ∈ s, (x i)^2 ≤ z i)
    (hy : ∀ i ∈ s, gram t Y i i ≤ z i) :
    0 ≤ (∑ i ∈ s, d i * z i) + (∑ i ∈ s, ∑ j ∈ s, E i j * gram t Y i j) -
      quad s R x := by
  have hp := lift_psd s t E Y (fun i => d i-w i) psd
  have h : (∑ i ∈ s, w i * (x i)^2) + (∑ i ∈ s, (d i-w i)*gram t Y i i) ≤
      ∑ i ∈ s, d i * z i := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (hx i hi) (hw i hi),
      mul_le_mul_of_nonneg_left (hy i hi) (sub_nonneg.mpr (hd i hi))]
  linarith only [hp,h,rad]

theorem rank_cost (s : Finset ι) (t : Finset κ) (Y : ι → κ → ℝ)
    (p : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * gram t Y i j) =
      ∑ l ∈ t, (∑ i ∈ s, p i * Y i l)^2 := by
  unfold gram
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  ring

theorem diag_bound (s : Finset ι) (t : Finset κ) (Y : ι → κ → ℝ)
    (w : ι → ℝ) (bound : ∑ i ∈ s, (w i)^2 ≤ 1) :
    (∑ j ∈ t, (∑ i ∈ s, w i * Y i j)^2) ≤
        ∑ i ∈ s, gram t Y i i := by
  unfold gram
  rw [sum_comm (s := s)]
  apply sum_le_sum
  intro j _
  have h := sum_mul_sq_le_sq_mul_sq s w (fun i => Y i j)
  apply le_trans h
  rw [show (∑ i ∈ s, Y i j * Y i j) = ∑ i ∈ s, (Y i j)^2 by simp only [sq]]
  exact mul_le_of_le_one_left (by positivity) bound

theorem charge_empty (l j v b : ℝ) :
    (0.816*l+0.190*j+0.046*v+0.0081*b)^2 ≤
      0.99*l^2+0.13*j^2+0.06*v^2+0.02*b^2 := by
  have h : (0.816:ℝ)^2/0.99 + 0.190^2/0.13 + 0.046^2/0.06 + 0.0081^2/0.02 ≤ 1 := by
    norm_num
  have hn : 0 ≤ 0.99*l^2+0.13*j^2+0.06*v^2+0.02*b^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_right h hn,
    sq_nonneg (0.816*0.13*j-0.190*0.99*l),
    sq_nonneg (0.816*0.06*v-0.046*0.99*l),
    sq_nonneg (0.816*0.02*b-0.0081*0.99*l),
    sq_nonneg (0.190*0.06*v-0.046*0.13*j),
    sq_nonneg (0.190*0.02*b-0.0081*0.13*j),
    sq_nonneg (0.046*0.02*b-0.0081*0.06*v)]

theorem keep_energy (l j v b u t x e : ℝ) (norm : x^2 = l^2+j^2)
    (read : 0.9999*x^2+0.003*u^2+0.134*t^2+0.25*b^2+0.06*v^2-
      0.677*j*t-0.071*x*b-(0.816*l+0.190*j+0.046*v+0.0081*b)^2 ≤ e) :
    0.002*(x^2+u^2) ≤ e := by
  have h₁ : 0.677*j*t ≤ 0.86*j^2+0.1335*t^2 := by
    linarith only [sq_nonneg (0.86*j-0.3385*t),sq_nonneg t]
  have h₂ : 0.071*x*b ≤ 0.0064*x^2+0.20*b^2 := by
    linarith only [sq_nonneg (0.20*b-0.0355*x),sq_nonneg x]
  linarith only [h₁,h₂,charge_empty l j v b,norm,read,sq_nonneg l,sq_nonneg j,
    sq_nonneg t,sq_nonneg b,sq_nonneg u]

end Xinghan.Packets
