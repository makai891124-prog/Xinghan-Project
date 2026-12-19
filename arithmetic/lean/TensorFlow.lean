import LowWalk

namespace Xinghan.TensorFlow
open Finset Xinghan.CrossPair
set_option maxHeartbeats 1250000

theorem no_trans (a b c ab ac bc : ℝ) :
    tri a b c ab ac bc - ab - ac - bc = 1-a-b-c := by
  unfold tri
  ring

theorem first_trans (a b c ab ac bc : ℝ) :
    tri a b c ab ac bc + step a ab - ac - bc = 1+a-b-c := by
  unfold tri step
  ring

theorem last_trans (a b c ab ac bc : ℝ) :
    tri a b c ab ac bc - ab - ac + step b bc = 1-a+b-c := by
  unfold tri step
  ring

theorem two_trans (a b c ab ac bc : ℝ) :
    tri a b c ab ac bc + step a ab - ac + step b bc = 1+a+b-c := by
  unfold tri step
  ring

theorem cancellation (a b c d e : ℝ) :
    (1+a+b-c) + (1+a-b-e) + 3*(1-a+c-d) + 2*(1-a-c-e) - 3*(1-a-d-e) = 4 := by
  ring

theorem one_correction (a b c : ℝ)
    (ha : |a| ≤ 1/3) (hb : |b| ≤ 1/3) (hc : |c| ≤ 1/3) :
    0 ≤ 1+a+b+c ∧ 1+a+b+c ≤ 2 := by
  rw [abs_le] at ha hb hc
  constructor <;> linarith

theorem cost : (1:ℝ)*8+1*6+3*6+2*4+3*4 = 52 := by norm_num

variable {ι : Type*}

theorem squared_load (s : Finset ι) (y : ι → ℝ) (u : ℝ)
    (h : ∀ i ∈ s, |y i| ≤ 2*u) (hu : 0 ≤ u) (hl : ∑ i ∈ s, |y i| ≤ 52) :
    ∑ i ∈ s, (y i)^2 ≤ 104*u := by
  calc
    _ ≤ ∑ i ∈ s, 2*u*|y i| := by
      refine sum_le_sum fun i hi => ?_
      have := mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg (y i))
      rw [← sq, sq_abs] at this
      exact this
    _ = 2*u*(∑ i ∈ s, |y i|) := (mul_sum ..).symm
    _ ≤ 2*u*52 := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 104*u := by ring

theorem energy (s : Finset ι) (y f : ι → ℝ) (u : ℝ)
    (h : ∀ i ∈ s, |y i| ≤ 2*u) (hu : 0 ≤ u) (hl : ∑ i ∈ s, |y i| ≤ 52)
    (he : ∑ i ∈ s, y i*f i = 4) :
    2 ≤ 13*u*(∑ i ∈ s, (f i)^2) := by
  have hw := sum_mul_sq_le_sq_mul_sq s y f
  rw [he] at hw
  have hg := mul_le_mul_of_nonneg_right (squared_load s y u h hu hl)
    (by positivity : 0 ≤ ∑ i ∈ s, (f i)^2)
  linarith

theorem global (s : Finset ι) (y f : ι → ℝ) (u : ℝ)
    (h : ∀ i ∈ s, |y i| ≤ 2*u) (hu : 0 ≤ u) (hl : ∑ i ∈ s, |y i| ≤ 52)
    (he : ∑ i ∈ s, y i*f i = 4) (hsmall : u ≤ 1/13) :
    2 ≤ ∑ i ∈ s, (f i)^2 := by
  exact (energy s y f u h hu hl he).trans <|
    mul_le_of_le_one_left (by positivity) (by linarith)

end Xinghan.TensorFlow
