import Mathlib

namespace Xinghan.Exchange

/-- A row of the disjointness and single-intersection matrices. P is the
Johnson exchange operator. All identities are supplied in cleared form. -/
theorem one_overlap {U : Type*} [AddCommGroup U] [Module ℝ U]
    (D₀ D₁ : U →ₗ[ℝ] ℝ) (P : U →ₗ[ℝ] U) (x : U) (n k l j : ℝ)
    (adj : ∀ z, l * (n-l) * D₀ (P z) =
      l * (n-k-l) * D₀ z + (n-k-l+1) * D₁ z)
    (eig : (l * (n-l)) • P x = (l * (n-l) - j * (n-j+1)) • x) :
    (n-k-l+1) * D₁ x = (k*l - j*(n-j+1)) * D₀ x := by
  have h := adj x
  have he := congrArg D₀ eig
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  linarith only [h, he]

theorem mask_response {U : Type*} [AddCommGroup U] [Module ℝ U]
    (D₀ D₁ : U →ₗ[ℝ] ℝ) (P : U →ₗ[ℝ] U) (x : U) (n k l j L : ℝ)
    (hL : 0 < L) (hgap : 0 < n-k-l+1)
    (adj : ∀ z, l * (n-l) * D₀ (P z) =
      l * (n-k-l) * D₀ z + (n-k-l+1) * D₁ z)
    (eig : (l * (n-l)) • P x = (l * (n-l) - j * (n-j+1)) • x) :
    D₀ x - D₁ x / L =
      (1 - (k*l - j*(n-j+1)) / (L*(n-k-l+1))) * D₀ x := by
  have h := one_overlap D₀ D₁ P x n k l j adj eig
  field_simp
  linarith only [h]

/-- Exact entropy-free envelope of the adjacent spectral ratio
for the first fifth of the layers. -/
theorem limit_margin (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 0.2) :
    (1-x)^3 * (2.58-x) < 0.96 * (2-x)^3 * (0.42-x) := by
  let t := 0.2-x
  have ht : 0 ≤ t := sub_nonneg.mpr hy
  have ha : 0 < 0.6152-0.04*t := by unfold t; linarith
  have he : 0.96 * (2-x)^3 * (0.42-x) - (1-x)^3 * (2.58-x) =
      (0.6152-0.04*t)*t^3 + 2.83968*t^2 + 2.569984*t + 0.0131584 := by
    unfold t
    ring
  rw [← sub_pos, he]
  positivity

theorem finite_margin (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 0.2) :
    (1.001-x)^3 * (2.582-x) < 0.98 * (1.998-x)^3 * (0.419-x) := by
  let t := 0.2-x
  have ht : 0 ≤ t := sub_nonneg.mpr hy
  have ha : 0 < 0.71574-0.02*t := by unfold t; linarith
  have he : 0.98 * (1.998-x)^3 * (0.419-x) - (1.001-x)^3 * (2.582-x) =
      (0.71574-0.02*t)*t^3 + 3.01335504*t^2 + 2.6789999966*t +
      0.02333310209304 := by
    unfold t
    ring
  rw [← sub_pos, he]
  positivity

/-- n, k, l, h and x are divided by the scale L. -/
theorem low_ratio (n k l h x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 0.2)
    (hk : 0.999 ≤ k) (hk' : k ≤ 1.001) (hl : 0.999 ≤ l) (hl' : l ≤ 1.001)
    (hn : 2.999 ≤ n) (hn' : n ≤ 3.001) (hh : 0.419 ≤ h) (hh' : h ≤ 0.42) :
    ((k-x)*(l-x)/((n-k-x)*(n-l-x))) *
     ((k-x)*(n-h-x)/((h-x)*(n-k-x))) < 0.98 := by
  have h₁ : 0 < k-x := by linarith
  have h₂ : 0 < l-x := by linarith
  have h₃ : 0 < n-h-x := by linarith
  have h₄ : 0 < n-k-x := by linarith
  have h₅ : 0 < n-l-x := by linarith
  have h₆ : 0 < h-x := by linarith
  have h₇ : 0 < 1.998-x := by linarith
  have h₈ : 0 < 0.419-x := by linarith
  have h₉ : 0 < 1.001-x := by linarith
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  calc
    _ ≤ ((1.001-x)*(1.001-x))*((1.001-x)*(2.582-x)) := by
      gcongr
      linarith
    _ = (1.001-x)^3*(2.582-x) := by ring
    _ < 0.98 * (1.998-x)^3 * (0.419-x) := finite_margin x hx hy
    _ = 0.98 * (((1.998-x)*(1.998-x))*((0.419-x)*(1.998-x))) := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem spectral_chain {B : ℕ → ℝ} {m : ℕ} (hb : B 0 = 1)
    (hs : ∀ i, i < m → B (i+1) ≤ 0.98 * B i) :
    ∀ i, i ≤ m → B i ≤ (0.98:ℝ)^i := by
  intro i hi
  induction i with
  | zero => simp [hb]
  | succ j ih =>
    rw [pow_succ']
    exact (hs j hi).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))

end Xinghan.Exchange
