import Chart

open Filter Topology Fourth
noncomputable section
namespace Eighth

def unfoldFee (A : Chart) (d : List ℂ → ℝ) (xs : List ℂ) := rounded d (xs.map A.symm)

theorem unfold_ok (A : Chart) {d : List ℂ → ℝ} (hd : Seed d) :
    IsFee (unfoldFee A d) := (hd.fee.pull snap).pull A.symm

theorem eqr (A : Chart) (r : ℝ) (z : ℂ) : A ((r:ℂ)*z) = (r:ℂ)*A z := by
  rw [← Complex.real_smul,A.map_smul,Complex.real_smul]

theorem unit_ne (A : Chart) (z : Circle) : A z ≠ 0 := by
  rw [Ne,A.map_eq_zero_iff]
  intro h
  have hh := Circle.norm_coe z
  rw [h,norm_zero] at hh
  exact zero_ne_one hh

def act (A : Chart) (z : Circle) : Circle := unitDir (A z) (unit_ne A z)

theorem act_cts (A : Chart) : Continuous (act A) := by
  have hc : Continuous fun z : Circle => A z := A.continuous.comp continuous_subtype_val
  exact (hc.div (Complex.continuous_ofReal.comp hc.norm)
    (fun z => by change (‖A z‖:ℂ) ≠ 0; exact_mod_cast (norm_ne_zero_iff.mpr (unit_ne A z)))).subtype_mk _

theorem act_neg (A : Chart) (z : Circle) : act A (-z) = - act A z := by
  apply Circle.coe_injective
  rw [Circle.coe_neg]
  simp [act,unitDir,neg_div]

theorem act_inv (A : Chart) (z : Circle) : act A.symm (act A z) = z := by
  have hh := congrArg A.symm (polar (A z) (unit_ne A z))
  rw [eqr,A.symm_apply_apply] at hh
  have he := congrArg norm hh
  rw [norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
  change ‖A z‖ * ‖A.symm (act A z)‖ = 1 at he
  apply Circle.coe_injective
  conv => rhs; rw [← hh]
  change (↑(act A.symm (act A z)):ℂ) = (‖A z‖:ℂ)*A.symm (act A z)
  conv => rhs; rw [← polar (A.symm (act A z)) (unit_ne A.symm (act A z))]
  rw [← mul_assoc,← Complex.ofReal_mul,he,Complex.ofReal_one,one_mul]
  rfl

def Approx (d : List ℂ → ℝ) (f : Circle → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ (x y : ℂ) (r : ℝ) (w : Circle), 0 < r →
      x - y = (r : ℂ) * (w : ℂ) → |d [x,y] - r * f w| ≤ ε * r + B

theorem pulled (A : Chart) {d : List ℂ → ℝ} (hd : Seed d) :
    ∃ g : Circle → ℝ, Continuous g ∧ (∀ z, 0 ≤ g z) ∧ (∃ z, 0 < g z) ∧
      (∀ z, g (-z) = g z) ∧ Approx (unfoldFee A d) g := by
  obtain ⟨f,hf,hn,⟨u,hu⟩,ha⟩ := hd.profile
  let g (z : Circle) := ‖A.symm z‖ * f (act A.symm z)
  have hc : Continuous fun z : Circle => A.symm z := A.symm.continuous.comp continuous_subtype_val
  refine ⟨g,hc.norm.mul (hf.comp (act_cts _)),fun z =>
    mul_nonneg (norm_nonneg _) (hn _),⟨act A u,?_⟩,?_,?_⟩
  · unfold g
    rw [act_inv]
    exact mul_pos (norm_pos_iff.mpr (unit_ne _ _)) hu
  · intro z
    simp only [g,Circle.coe_neg,map_neg,norm_neg,act_neg,Sixth.profile_even hd ha]
  intro ε hε
  let K := ‖A.symm.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨B,hB,he⟩ := Sixth.affine_error hd hf hn ha (ε/K) (div_pos hε hK)
  refine ⟨B,hB,fun x y r w hr hw => ?_⟩
  have hb : ‖A.symm w‖ ≤ K := by
    have h := A.symm.toContinuousLinearMap.le_opNorm (w:ℂ)
    rw [Circle.norm_coe,mul_one] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  have hy : A.symm x - A.symm y = ((r * ‖A.symm w‖ : ℝ):ℂ) * (act A.symm w : ℂ) := by
    rw [← map_sub,hw,eqr,Complex.ofReal_mul,mul_assoc,act,polar]
  have h := he _ _ _ _ (mul_pos hr (norm_pos_iff.mpr (unit_ne _ _))) hy
  rw [mul_assoc r] at h
  refine h.trans (add_le_add_left ?_ _)
  calc
    _ ≤ ε/K * (r*K) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb hr.le) (by positivity)
    _ = ε*r := by field_simp

end Eighth
