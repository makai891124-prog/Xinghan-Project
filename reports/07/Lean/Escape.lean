import EvenMix

/-! On the nonzero Gaussian lattice the scale condition follows from projective
mixing. The estimate is uniform over atomic probability laws with finite support. -/
open Fourth MeasureTheory Filter Topology Mixing
noncomputable section
namespace Sixth

def peak (m : ℕ) (z : Circle) : ℝ := |(z : ℂ).re|^m

private lemma peak_cts (m : ℕ) : Continuous (peak m) :=
  (Complex.continuous_re.comp continuous_subtype_val).abs.pow m

private lemma peak_even (m : ℕ) (z : Circle) : peak m (-z) = peak m z := by
  simp [peak]

private lemma peak_nn (m : ℕ) (z : Circle) : 0 ≤ peak m z :=
  pow_nonneg (abs_nonneg _) _

private lemma re_strict {z : Circle} (h : z ∉ ({1,-1} : Set Circle)) : |(z : ℂ).re| < 1 := by
  have hb := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at hb
  by_contra! bad
  have he := le_antisymm hb bad
  have hs := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hs
  have him : (z : ℂ).im = 0 := by
    have hh := sq_abs (z : ℂ).re
    rw [he] at hh
    nlinarith
  apply h
  rcases le_total 0 (z : ℂ).re with hp|hp
  · rw [abs_of_nonneg hp] at he
    exact Or.inl (Circle.ext (by simpa [Complex.ext_iff] using And.intro he him))
  · rw [abs_of_nonpos hp] at he
    exact Or.inr (Circle.ext (by simp [Complex.ext_iff,him]; linarith))

theorem peak_vanish :
    Tendsto (fun m => ∫ z, peak m z ∂circleProb) atTop (𝓝 0) := by
  let : Infinite Circle :=
    Infinite.of_injective (AddCircle.homeomorphCircle (T := 1) one_ne_zero)
      (AddCircle.homeomorphCircle one_ne_zero).injective
  have h : ∀ᵐ z ∂circleProb, z ∉ ({1,-1} : Set Circle) := by
    rw [ae_iff]
    exact measure_mono_null (fun _ hx => not_not.mp hx) ((Set.toFinite ({1,-1} : Set Circle)).measure_zero circleProb)
  have bd (m : ℕ) : ∀ᵐ z ∂circleProb, ‖peak m z‖ ≤ 1 := by
    filter_upwards [h] with z hz
    rw [Real.norm_of_nonneg (peak_nn m z)]
    exact pow_le_one₀ (abs_nonneg _) (re_strict hz).le
  have hl : ∀ᵐ z ∂circleProb, Tendsto (fun m => peak m z) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [h] with z hz
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (re_strict hz)
  simpa using tendsto_integral_of_dominated_convergence (μ := circleProb) (F := peak)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (fun m => (peak_cts m).aestronglyMeasurable)
    (integrable_const _) bd hl

private def box (M : ℕ) : Finset Site :=
  Finset.Icc (-(M:ℤ)) M ×ˢ Finset.Icc (-(M:ℤ)) M

private def point (x : Site) : Circle :=
  if h : embed x ≠ 0 then unitDir (embed x) h else 1

private lemma member {M : ℕ} {v : ℂ} (hg : Grid v) (h : ‖v‖ ≤ M) :
    readSite v ∈ box M := by
  let x := readSite v
  have he : embed x = v := emb_read hg
  have h₁ := (Complex.abs_re_le_norm v).trans h
  have h₂ := (Complex.abs_im_le_norm v).trans h
  rw [← he] at h₁ h₂
  simp only [embed,Complex.add_re,Complex.add_im,Complex.intCast_re,Complex.intCast_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im] at h₁ h₂
  have a : |(x.1 : ℝ)| ≤ M := by simpa using h₁
  have b : |(x.2 : ℝ)| ≤ M := by simpa using h₂
  rw [abs_le] at a b
  change x ∈ box M
  rw [box,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  exact_mod_cast And.intro a b

private lemma one_le_length {v : ℂ} (hg : Grid v) (h : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hg
  by_cases h₁ : a = 0
  · have h₂ : b ≠ 0 := by
      intro hb0
      apply h
      exact Complex.ext (by simp [ha,h₁]) (by simp [hb,hb0])
    refine le_trans ?_ (Complex.abs_im_le_norm v)
    rw [hb]
    exact_mod_cast Int.one_le_abs h₂
  · refine le_trans ?_ (Complex.abs_re_le_norm v)
    rw [ha]
    exact_mod_cast Int.one_le_abs h₁

private lemma atom_bound (b : Batch) (i : Fin b.size) (M m : ℕ) (hM : 0 < M) :
    1 ≤ ‖b.v i‖ * (1/(M:ℝ) + ∑ x ∈ box M, peak m ((point x)⁻¹ * b.u i)) := by
  have hnn (x : Site) (_ : x ∈ box M) : 0 ≤ peak m ((point x)⁻¹ * b.u i) := peak_nn _ _
  rcases le_total ‖b.v i‖ (M:ℝ) with h|h
  · have hx : point (readSite (b.v i)) = b.u i := by
      unfold point
      simp only [emb_read (b.grid i),dite_eq_left (b.nz i),Batch.u]
    have hs := Finset.single_le_sum hnn (member (b.grid i) h)
    rw [hx,inv_mul_cancel] at hs
    have h1 : peak m 1 = 1 := by simp [peak]
    rw [h1] at hs
    exact one_le_mul_of_one_le_of_one_le (one_le_length (b.grid i) (b.nz i))
      (hs.trans (le_add_of_nonneg_left (by positivity)))
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg hnn)) (norm_nonneg _))
    rw [← mul_div_assoc,mul_one]
    exact (one_le_div (by positivity : 0 < (M:ℝ))).mpr h

theorem inverse_bound (b : Batch) (M m : ℕ) (hM : 0 < M) :
    1/b.scale ≤ 1/(M:ℝ) + ∑ x ∈ box M, b.avg (peak m) (point x)⁻¹ := by
  have one (i : Fin b.size) :
      b.w i / b.scale ≤ b.q i * (1/(M:ℝ) +
          ∑ x ∈ box M, peak m ((point x)⁻¹ * b.u i)) := by
    have he := mul_le_mul_of_nonneg_left (atom_bound b i M m hM)
      (div_nonneg (b.nn i) b.scale_pos.le)
    rw [mul_one] at he
    refine he.trans_eq ?_
    rw [Batch.q]
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => one i
  simp only [← Finset.sum_div,b.mass,mul_add,Finset.sum_add_distrib,
    ← Finset.sum_mul,b.q_sum,one_mul] at h
  simp only [Finset.mul_sum] at h
  unfold Batch.avg
  rw [Finset.sum_comm (s := box M)]
  exact h

theorem scale_of_even {s : ℕ → Batch} (h : EvenDies s) :
    Tendsto (fun n => (s n).scale) atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 (2*R))
  have hpos : 0 < (M:ℝ) := (le_max_left _ _).trans_lt hM
  have hMR : 2*R < M := (le_max_right _ _).trans_lt hM
  let A := box M
  let δ := 1/((M:ℝ)*(A.card+1:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm⟩ := (peak_vanish.eventually_lt_const (half_pos hd)).exists
  obtain ⟨N,hN⟩ := even_uniform h (peak m) (peak_cts m) (peak_even m) _ (half_pos hd)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hu (x : Site) (_ : x ∈ A) : (s n).avg (peak m) (point x)⁻¹ ≤ δ := by
    have hh := abs_lt.mp (hN n hn (point x)⁻¹)
    linarith
  have hsum := A.sum_le_card_nsmul (fun x : Site => (s n).avg (peak m) (point x)⁻¹) δ hu
  rw [nsmul_eq_mul] at hsum
  have hsmall : (A.card:ℝ) * δ ≤ 1/(M:ℝ) := by
    have haux : (0:ℝ) < A.card+1 := by positivity
    unfold δ
    field_simp
    linarith
  have hi := (inverse_bound (s n) M m (by exact_mod_cast hpos)).trans
    (add_le_add_right (hsum.trans hsmall) _)
  rw [← add_div] at hi
  have hnpos := (s n).scale_pos
  rw [div_le_div_iff₀ hnpos hpos] at hi
  linarith

end Sixth
