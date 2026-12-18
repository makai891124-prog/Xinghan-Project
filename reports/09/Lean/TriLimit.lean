import LatticeLimit
import TriChart

open Fourth Seventh.Hex
noncomputable section
namespace Eighth.Tri

variable (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)

theorem triangle_limit (u : Site) (hu : u ≠ 0) :
    AllBinary chart u (paths α γ long.1 long.2.2.1 p q hp hP hq hQ) ↔
      (p < 1 ∧ q < 1 ∧ 0 < p+q) ∨ (q=1 ∧ p=Real.sqrt 3 / Real.sqrt 7) := by
  rw [lattice_limit _ _ _ _ _ _ _ _ _ _ _ _ hu keeps_a keeps_c,and_iff_right hex_separation.2.1,Good]
  obtain ⟨a,_,b,_,_⟩ := lengths
  have ha : Real.sqrt 7 = ‖α‖ := by rw [← a,Real.sqrt_sq (norm_nonneg _)]
  have hb : Real.sqrt 3 = ‖γ‖ := by rw [← b,Real.sqrt_sq (norm_nonneg _)]
  have hlt : ‖γ‖ < ‖α‖ := by nlinarith [long.1,long.2.2.1]
  have hn : ‖γ‖*q < ‖α‖ := lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hQ) hlt
  have ht : 0 < ‖α‖ := zero_lt_one.trans long.1
  rw [ha,hb,eq_div_iff ht.ne',mul_comm p]
  constructor
  · rintro (h|⟨_,_,h⟩|⟨h,_,e⟩)
    · exact Or.inl h
    · exact (hn.ne h).elim
    · exact Or.inr ⟨h,e⟩
  · rintro (h|⟨h,e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h,(mul_lt_mul_iff_right₀ ht).mp (by rw [e,mul_one];exact hlt),e⟩)

theorem alternate_limits (u : Site) (hu : u ≠ 0) (ha : p < 1) (hb : q < 1) (hs : 0 < p+q) :
    AllBinary chart u (paths α β long.1 long.2.1 p q hp hP hq hQ) ∧
    AllBinary chart u (paths δ η long.2.2.2.1 long.2.2.2.2 p q hp hP hq hQ) := by
  rw [lattice_limit _ _ _ _ _ _ _ _ _ _ _ _ hu keeps_a keeps_b,
      lattice_limit _ _ _ _ _ _ _ _ _ _ _ _ hu keeps_d keeps_e]
  exact ⟨⟨hex_separation.1,Or.inl ⟨ha,hb,hs⟩⟩,
    ⟨hex_separation.2.2,Or.inl ⟨ha,hb,hs⟩⟩⟩

end Eighth.Tri
