import Mathlib
namespace Xinghan.Ratio
open Finset
set_option autoImplicit false

variable {α β : Type}
def load (S : Finset α) (a b : α → ℚ) : ℚ := ∑ i ∈ S, a i^2 / b i

theorem split (m n r s : ℚ) (hr : 0 < r) (hs : 0 < s) :
    m^2/r + n^2/s - (m+n)^2/(r+s) = (s*m-r*n)^2/(r*s*(r+s)) := by
  have h : 0 < r+s := by positivity
  field_simp
  ring

theorem merge (m n r s : ℚ) (hr : 0 < r) (hs : 0 < s) :
    (m+n)^2/(r+s) ≤ m^2/r+n^2/s ∧
    ((m+n)^2/(r+s) = m^2/r+n^2/s ↔ s*m = r*n) := by
  have h := split m n r s hr hs
  have ht : 0 < r*s*(r+s) := by positivity
  constructor
  · exact sub_nonneg.mp (h.symm ▸ (div_nonneg (sq_nonneg (s*m-r*n)) ht.le))
  rw [eq_comm, ← sub_eq_zero,h,div_eq_zero_iff]
  simp [ht.ne',sub_eq_zero]

theorem product (S : Finset α) (T : Finset β) (a b : α → ℚ) (c d : β → ℚ) :
    load (S ×ˢ T) (fun x => a x.1*c x.2) (fun x => b x.1*d x.2) =
       load S a b * load T c d := by
  simp only [load, sum_product, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [mul_pow,div_mul_div_comm]

theorem normalized (S : Finset α) (m r : α → ℚ) (hm : ∑ i ∈ S, m i = 4)
    (hr : ∑ i ∈ S, r i = 3) (hp : ∀ i ∈ S, 0 < r i) :
    load S (fun i => m i/4-r i/3) (fun i => r i/3) =
      3/16 * load S m r - 1 := by
  have t (i : α) (hi : i ∈ S) :
      (m i/4-r i/3)^2 / (r i/3) = (3/16)*(m i^2/r i) - m i/2 + r i/3 := by
    have h := hp i hi
    field_simp
    ring
  unfold load
  rw [sum_congr rfl t,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,← sum_div,hm,hr]
  norm_num
  ring

theorem law (C ξ : ℚ) (hc : 0 ≤ C) (h : ξ = 3/16*C-1) :
    36/(12+C) = 27/(13+4*ξ) ∧ (2 ≤ 36/(12+C) ↔ ξ ≤ 1/8) := by
  have ha : 0 < 12+C := by linarith
  have hb : 0 < 13+4*ξ := by linarith
  constructor
  · apply (div_eq_div_iff ha.ne' hb.ne').mpr
    linarith
  rw [le_div_iff₀ ha]
  constructor <;> intro u <;> linarith

theorem log_product (x y : ℝ) (a : 0 < x) (b : 0 < y) :
    Real.log (x*y) = Real.log x + Real.log y :=
  Real.log_mul a.ne' b.ne'

theorem no_triangle :
    let x := (3:ℚ)^2/16/(1/2) + (1:ℚ)^2/16/(1/2)
    let y := (1:ℚ)/4/(1/4) + (1:ℚ)/4/(3/4)
    let z := (3:ℚ)^2/16/(1/4) + (1:ℚ)^2/16/(3/4)
    x*y < z := by norm_num

end Xinghan.Ratio

