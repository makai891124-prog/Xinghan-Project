import Mathlib

namespace Xinghan.Compression
open Finset

variable {ι : Type*}

noncomputable def pairing (S : Finset ι) (P A : ι → ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, P i j * A i j

theorem projection_square (S : Finset ι) (P : ι → ι → ℝ)
    (hs : ∀ i ∈ S, ∀ j ∈ S, P i j = P j i)
    (hi : ∀ i ∈ S, ∑ j ∈ S, P i j * P j i = P i i) :
    pairing S P P = ∑ i ∈ S, P i i := by
  refine sum_congr rfl fun i h => ?_
  rw [← hi i h]
  exact sum_congr rfl fun j hj => by rw [hs i h j hj]

theorem pair_sq (S : Finset ι) (P A : ι → ι → ℝ) :
    pairing S P A ^ 2 ≤ pairing S P P * pairing S A A := by
  have h := sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
    (fun p => P p.1 p.2) (fun p => A p.1 p.2)
  simpa only [sum_product, pairing, sq] using h

theorem rank_one_floor (x y : ℝ) :
    -(12*y-17*x)^2 / 145 ≤ y^2-x^2 := by
  linarith [sq_nonneg (17*y-12*x)]

theorem midpoint_error (t : ℝ) (hl : 1/4 ≤ t) (hu : t ≤ 1/3) :
    (12/(1-t)-17)^2 ≤ 1 := by
  have hd : 0 < 1-t := by linarith
  have h₁ : 16 ≤ 12/(1-t) := (le_div_iff₀ hd).mpr (by linarith)
  have h₂ : 12/(1-t) ≤ 18 := (div_le_iff₀ hd).mpr (by linarith)
  nlinarith

theorem compression_three (S : Finset ι) (P R E : ι → ι → ℝ)
    (hs : ∀ i ∈ S, ∀ j ∈ S, P i j = P j i)
    (hi : ∀ i ∈ S, ∑ j ∈ S, P i j * P j i = P i i)
    (ht : ∑ i ∈ S, P i i = 3)
    (he : pairing S E E ≤ (0.692:ℝ)^2)
    (hR : 3 - 0.002 - 0.0001 + pairing S P E ≤ pairing S P R)
    (projected : ℝ) (hp : projected ≤ 1.793) :
    0.005 ≤ pairing S P R - projected := by
  have h := pair_sq S P E
  rw [projection_square S P hs hi, ht] at h
  have hv : -1.199 ≤ pairing S P E := by nlinarith only [h,he]
  linarith

/-- Only the value on prime inputs and the complementary measure enter. -/
theorem complement (a b x s z m : ℝ) (hm : b*m < 1) (hm' : 0 ≤ m)
    (active : x^2 ≤ m*z)
    (inactive : b*(x-s)^2 ≤ (1-b*m)*(a-z)) :
    (x-m*b*s)^2 ≤ (m - b*m^2)*(a - b*s^2) := by
  have hp : 0 ≤ 1-b*m := by linarith
  have h₁ := mul_le_mul_of_nonneg_left active hp
  have h₂ := mul_le_mul_of_nonneg_left inactive hm'
  linarith only [h₁,h₂]

variable {κ : Type*}

theorem compress_sum (S : Finset ι) (A : Finset κ) (v : κ → ι → ℝ) (M : ι → ι → ℝ) :
    (∑ k ∈ A, pairing S (fun i j => v k i * v k j) M) =
    pairing S (fun i j => ∑ k ∈ A, v k i * v k j) M := by
  unfold pairing
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp only [sum_mul]

theorem no_three (S : Finset ι) (A : Finset κ) (v : κ → ι → ℝ) (P R E T : ι → ι → ℝ)
    (card : A.card = 3)
    (basis : P = fun i j => ∑ k ∈ A, v k i * v k j)
    (hs : ∀ i ∈ S, ∀ j ∈ S, P i j = P j i)
    (hi : ∀ i ∈ S, ∑ j ∈ S, P i j * P j i = P i i)
    (ht : ∑ i ∈ S, P i i = 3)
    (he : pairing S E E ≤ (0.692:ℝ)^2)
    (hR : 3 - 0.002 - 0.0001 + pairing S P E ≤ pairing S P R)
    (hT : pairing S P T ≤ 1.795)
    (small : ∀ k ∈ A, pairing S (fun i j => v k i * v k j) R -
      pairing S (fun i j => v k i * v k j) T < 0.001) : False := by
  have h := compression_three S P R E hs hi ht he hR (pairing S P T - 0.002) (by linarith)
  have hn : A.Nonempty := card_pos.mp (by omega)
  have hu := sum_lt_sum_of_nonempty hn small
  rw [sum_sub_distrib, compress_sum, compress_sum, ← basis, sum_const, card] at hu
  norm_num at hu
  linarith

end Xinghan.Compression
