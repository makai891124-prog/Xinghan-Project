import ElementaryMertens
namespace Xinghan.BandMass
open Real Finset
open ArithmeticFunction hiding log

theorem interval {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |∑ d ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (Λ d) / d - (log y - log x)| ≤ 2 * (log 4 + 4) := by
  have ha := Mertens.sum_mangoldt_div_eq_log hx
  have hb := Mertens.sum_mangoldt_div_eq_log (hx.trans hxy)
  have hu : Ioc 0 ⌊y⌋₊ = Ioc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    have hm := Nat.floor_mono hxy
    ext d
    simp only [mem_Ioc,mem_union]
    omega
  have hd : Disjoint (Ioc 0 ⌊x⌋₊) (Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    rw [disjoint_left]
    intro i hi hj
    exact not_lt.mpr (mem_Ioc.mp hi).2 (mem_Ioc.mp hj).1
  rw [hu,sum_union hd] at hb
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

/-- No assumption about the distribution of the selected subset of primes. -/
theorem selected {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y) :
    log x * ∑ p ∈ s, (p : ℝ)⁻¹ ≤ log y - log x + 2 * (log 4 + 4) := by
  have hsub : s ⊆ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    intro p hp
    obtain ⟨_,h,k⟩ := hs p hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ x)).mpr h, Nat.le_floor k⟩
  calc
    _ ≤ ∑ p ∈ s, (Λ p) / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,h,_⟩ := hs p hp
      rw [vonMangoldt_apply_prime pp, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (log_le_log (by linarith) h.le) (by positivity)
    _ ≤ ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (Λ p) / p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
    _ ≤ _ := by linarith [(abs_le.mp (interval hx.le hxy)).2]
end Xinghan.BandMass
