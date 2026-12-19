import BlueCap
namespace Xinghan.Blue.Four
open Finset Parity

variable {N j : ℕ} {x : Fin 8 → ℕ} {w : ℕ →₀ ℚ}

/-- A single assignment of eight labels, evaluated on arbitrary affordable
coefficients. Equality holds before taking any averages or squares. -/
theorem scalar (j : ℕ) (hf : fits N x) (c : Pattern → ℚ) :
    ∑ i, (sign i : ℚ)*(1-∑ B ∈ cheap N (activeRows N j),
      c B * pulse B ((row i).image x)) = 1 := by
  simp only [mul_sub,mul_one,mul_sum,sum_sub_distrib]
  have hm : ∑ i, (sign i : ℚ) = 1 := by exact_mod_cast total
  rw [hm,sum_comm,sub_eq_self]
  refine sum_eq_zero fun B hb => ?_
  have h : (∑ i, (sign i : ℚ)*pulse B ((row i).image x)) = 0 := by
    have ht := congrArg (fun a : ℤ => (a:ℚ)) (cancel hf hb)
    simpa [pulse] using ht
  rw [← mul_zero (c B),← h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cauchy (f : Fin 27 → ℚ) (h : ∑ i, (sign i : ℚ) * f i = 1) :
    1/181 ≤ ∑ i, (f i)^2 := by
  have hp : ∑ i, (sign i : ℚ)^2 = 181 := by exact_mod_cast power
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => (sign i : ℚ)) f
  rw [h,hp] at hs
  linarith

theorem local_bound (hf : fits N x) (r : Fin 27 → ℕ) (hr : ∀ i, r i ∈ samples N j x i)
    (hw : allowed N w) : 1/181 ≤ energy N (univ.image r) w := by
  have he (i : Fin 27) : lab N (r i) = (row i).image x := (mem_filter.mp (hr i)).2
  have hi : Function.Injective r := by
    intro i k h
    have hh : (row i).image x = (row k).image x := by rw [← he,← he,h]
    apply separated
    exact Subset.antisymm ((image_subset_image_iff hf.1).mp hh.le)
      ((image_subset_image_iff hf.1).mp hh.ge)
  obtain ⟨c,hc⟩ := compressRows N _ (activeNZ N j) w hw
  rw [energy,sum_image hi.injOn]
  refine cauchy (fun i => residual N w (r i)) ?_
  refine Eq.trans ?_ (scalar j hf c)
  exact sum_congr rfl fun i _ => by
    rw [← he i]
    exact congrArg (fun z => (sign i : ℚ) * z) (hc _ (mem_filter.mp (hr i)).1)

end Xinghan.Blue.Four
