import Mathlib
open Matrix
open scoped Matrix
namespace Xinghan.CriticalBlock
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem reduce {J : Matrix ι ι ℝ} (h : J.PosDef) (Y : Matrix ι κ ℝ) :
    (J - Y * Yᴴ).PosSemidef ↔ (1 - Yᴴ * J⁻¹ * Y).PosSemidef := by
  let _ : Invertible J := h.isUnit.invertible
  let _ : Invertible (1 : Matrix κ κ ℝ) := invertibleOne
  have h1 : (1 : Matrix κ κ ℝ).PosDef := PosDef.one
  have a := PosDef.fromBlocks₁₁ Y (1 : Matrix κ κ ℝ) h
  have b := PosDef.fromBlocks₂₂ J Y h1
  simpa using b.symm.trans a

def gramValue (G : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := star x ⬝ᵥ G *ᵥ x

theorem scale (G : Matrix ι ι ℝ) (x : ι → ℝ) (c : ℝ) :
    gramValue G (c • x) = c^2 * gramValue G x := by
  simp [gramValue, mulVec_smul,smul_dotProduct,dotProduct_smul,pow_two,mul_assoc]

theorem affine (G : Matrix ι ι ℝ) (hg : G.PosSemidef) (i : ι) (a : ℝ) :
    (∀ x, x i = 1 → a ≤ gramValue G x) ↔
    (∀ x, a * (x i)^2 ≤ gramValue G x) := by
  constructor
  · intro t x
    by_cases hx : x i = 0
    · rw [hx]
      simpa [gramValue] using hg.dotProduct_mulVec_nonneg x
    have e := t ((x i)⁻¹ • x) (by simp [hx])
    rw [scale] at e
    rw [inv_pow, inv_mul_eq_div] at e
    exact (le_div_iff₀ (sq_pos_of_ne_zero hx)).mp e
  · intro t x hx
    simpa only [hx,one_pow,mul_one] using t x

theorem decision (G J : Matrix ι ι ℝ) (hg : G.PosSemidef) (hj : J.PosDef)
    (Y : Matrix ι κ ℝ) (i : ι) (a : ℝ) (hs : (J - Y * Yᴴ).IsHermitian)
    (eq : ∀ x : ι → ℝ, gramValue (J - Y * Yᴴ) x = gramValue G x - a * (x i)^2) :
    (∀ x, x i = 1 → a ≤ gramValue G x) ↔ (1 - Yᴴ * J⁻¹ * Y).PosSemidef := by
  rw [affine G hg i a, ← reduce hj Y, posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hs,fun x => ?_⟩
    change 0 ≤ gramValue (J - Y * Yᴴ) x
    rw [eq,sub_nonneg]
    exact h x
  · rintro ⟨_,t⟩ x
    have b := t x
    change 0 ≤ gramValue (J - Y * Yᴴ) x at b
    rw [eq,sub_nonneg] at b
    exact b

theorem small_modes (I D : Finset ℕ) (F : ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (low : ∀ j ∈ D, μ j ≤ -(1:ℝ)/4)
    (hs : (∑ j ∈ D, μ j ^2) ≤ ∑ i ∈ I, ∑ k ∈ I, F i k ^2) :
    (D.card:ℝ) ≤ 16 * ∑ i ∈ I, ∑ k ∈ I, F i k ^2 := by
  have le : ∑ _j ∈ D, (1:ℝ) ≤ ∑ j ∈ D, 16*μ j^2 := by
    exact Finset.sum_le_sum fun j hj => by nlinarith [low j hj, sq_nonneg (μ j + 1/4)]
  rw [← Finset.mul_sum] at le
  simpa using le.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16))

theorem narrow_tail (I : Finset ℕ) (c t : ℕ → ℝ)
    (R h : ℝ) (hr : 16 < R) (hh : h ≤ 2)
    (ht : ∀ j ∈ I, 0 < t j) (hc : ∑ j ∈ I, c j ^ 2 ≤ 2)
    (bad : R/2 < h + ∑ j ∈ I, c j ^ 2 / t j) :
    R/4 < ∑ j ∈ I.filter (fun i => t i ≤ 16/R), c j ^2 / t j := by
  classical
  let D := I.filter (fun i => t i ≤ 16/R)
  have rp : 0 < R := by linarith
  have tail : (∑ j ∈ I \ D, c j^2 / t j) ≤ R/8 := by
    calc
      _ ≤ ∑ j ∈ I \ D, (R/16)*c j^2 := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hj
        have lt : 16/R < t j := lt_of_not_ge (fun he => b (Finset.mem_filter.mpr ⟨a,he⟩))
        rw [div_lt_iff₀ rp] at lt
        rw [div_le_iff₀ (ht j a)]
        nlinarith [mul_le_mul_of_nonneg_right lt.le (sq_nonneg (c j))]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have b : (∑ j ∈ I \ D, c j^2) ≤ ∑ j ∈ I, c j^2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
        nlinarith
  have ds : D ⊆ I := Finset.filter_subset _ _
  have he := Finset.sum_sdiff ds (f := fun j => c j^2 / t j)
  change R/4 < ∑ j ∈ D, c j^2 / t j
  linarith

end
end Xinghan.CriticalBlock
