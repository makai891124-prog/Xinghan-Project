import MixedCore
namespace Xinghan.Least
open Finset
variable {ι κ : Type*} (R : Finset ι) (C : Finset κ) (A : ι → κ → ℚ)
    (m : ι → ℚ)

def line (w : κ → ℚ) (r : ι) : ℚ := 1 + ∑ k ∈ C, A r k * w k

def normal (u : ι → ℚ) : Prop := ∀ k ∈ C, ∑ r ∈ R, m r * u r * A r k = 0

theorem test {u : ι → ℚ} (hu : normal R C A m u) (w : κ → ℚ) :
    ∑ r ∈ R, m r * u r * line C A w r = ∑ r ∈ R, m r * u r := by
  simp only [line,mul_add,mul_one,mul_sum,sum_add_distrib,add_eq_left]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  simp only [← mul_assoc,← sum_mul,hu k hk,zero_mul]

theorem complete (v w : κ → ℚ) (hv : normal R C A m (line C A v)) :
    (∑ r ∈ R, m r * (line C A w r)^2) =
      (∑ r ∈ R, m r * line C A v r) +
      ∑ r ∈ R, m r * (line C A w r - line C A v r)^2 := by
  have a := test R C A m hv v
  have b := test R C A m hv w
  calc
    _ = ∑ r ∈ R, (2*(m r * line C A v r * line C A w r) -
         m r * line C A v r * line C A v r +
         m r * (line C A w r - line C A v r)^2) := by
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,a,b];ring

theorem optimal (v w : κ → ℚ) (hm : ∀ r ∈ R, 0 ≤ m r)
    (hv : normal R C A m (line C A v)) :
    (∑ r ∈ R, m r * (line C A v r)^2) ≤ ∑ r ∈ R, m r * (line C A w r)^2 := by
  rw [complete R C A m v w hv,complete R C A m v v hv]
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,sum_const_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun r hr => mul_nonneg (hm r hr) (sq_nonneg _))

end Xinghan.Least
