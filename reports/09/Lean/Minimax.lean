import CountTest

open Fourth Sixth.Response
noncomputable section
namespace Seventh.Turn

def loadMax (T : Op) (m : ℤ) : ℤ := max (count (plus T m) : ℤ) (count (minus T m) : ℤ)

theorem exact_load (T : Op) (hs : Function.Surjective T) {m : ℤ} (hm : 1 ≤ m) :
    loadMax T m = m^2 + det T + m * |tr T| := by
  have hd := det_unit hs
  have h₀ : 0 ≤ m^2 + det T := by nlinarith [show -1 ≤ det T by omega]
  rw [loadMax,count_exact,count_exact,det_plus,det_minus]
  rcases le_total 0 (tr T) with h|h
  · rw [abs_of_nonneg h]
    have h₁ : 0 ≤ m * tr T := mul_nonneg (by omega) h
    simp only [abs_eq_max_neg]
    omega
  · rw [abs_of_nonpos h,mul_neg]
    have h₁ : m * tr T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h
    simp only [abs_eq_max_neg]
    omega

theorem small_load (T : Op) (hs : Function.Surjective T) (hi : Function.Injective (plus T 1))
    {m : ℤ} (hm : 2 ≤ m) :
    m^2+1 ≤ loadMax T m ∧
      (loadMax T m = m^2+1 ↔ T^2 = -1 ∨ (m = 2 ∧ det T = -1 ∧ |tr T| = 1)) := by
  rw [exact_load T hs (by omega : 1 ≤ m)]
  by_cases ht : tr T = 0
  · have h : T^2 = -1 := (balance_law T (show 1 < m^2 by nlinarith)).mpr
      ⟨hs,hi,(balance_identity T (show m ≠ 0 by omega)).mpr (Or.inl ht)⟩
    simp [ht,(square_trace h).1,h]
  have h : T^2 ≠ -1 := fun hh => ht (square_trace hh).2
  have hd := det_unit hs
  have ha : 1 ≤ |tr T| := by rw [abs_eq_max_neg]; omega
  have hb : m ≤ m*|tr T| := by nlinarith
  have hc : 2*|tr T| ≤ m*|tr T| := by nlinarith
  constructor
  · omega
  constructor
  · intro e
    right
    omega
  · rintro (e|⟨rfl,h₁,h₂⟩)
    · contradiction
    rw [h₁,h₂]
    norm_num

theorem minimax (T : Op) (hs : Function.Surjective T) (hi : Function.Injective (plus T 1))
    {m : ℤ} (hm : 3 ≤ m) : m^2+1 ≤ loadMax T m ∧ (loadMax T m = m^2+1 ↔ T^2 = -1) := by
  simpa [show m ≠ 2 by omega] using small_load T hs hi (show 2 ≤ m by omega)

end Seventh.Turn
