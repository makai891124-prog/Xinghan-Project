import TurnExamples
import Counting

open Fourth Sixth.Response
noncomputable section
namespace Seventh.Turn

/-- Infinite quotient is encoded by 0, outside the alphabet of positive counts. -/
theorem count_exact (T : Op) : (count T : ℤ) = |det T| := by
  by_cases hd : det T ≠ 0
  · rw [card_image T (det_inj hd),Int.natCast_natAbs]
  push Not at hd
  rw [hd,abs_zero]
  by_contra h
  let N := LinearMap.range T.toIntLinearMap
  have pre (z : Site) : ∃ w : Site, T w = count T • z := by
    change count T • z ∈ N
    apply (Submodule.Quotient.mk_eq_zero N).mp
    rw [← Submodule.mkQ_apply,map_nsmul]
    obtain ⟨a,ha⟩ := addOrderOf_dvd_natCard (N.mkQ z)
    change Nat.card (Site ⧸ N) • N.mkQ z = 0
    rw [ha,mul_comm,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero]
  obtain ⟨x,hx⟩ := pre (1,0)
  obtain ⟨y,hy⟩ := pre (0,1)
  have he : (T x).1 * (T y).2 - (T y).1 * (T x).2 = (count T : ℤ)^2 := by
    rw [hx,hy]; simp [sq]
  have hh : det T * (x.1*y.2-y.1*x.2) = (count T : ℤ)^2 := by
    rw [columns T x,columns T y] at he
    unfold det
    simp at he
    linear_combination he
  rw [hd,zero_mul] at hh
  exact (pow_ne_zero 2 h) hh.symm

theorem three_counts (T : Op) : T^2 = -1 ↔ count (plus T 1) = 2 ∧
    count (minus T 1) = 2 ∧ count (plus T 2) = 5 := by
  rw [count_law,← count_exact,← count_exact,← count_exact]
  omega

theorem two_actual (a b : ℤ) : ∃ T : Op, T^2 ≠ -1 ∧
    (count (plus T a) : ℤ) = a^2+1 ∧ (count (plus T b) : ℤ) = b^2+1 := by
  simp only [count_exact]
  exact two_counts_fail a b

end Seventh.Turn
