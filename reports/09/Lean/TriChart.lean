import Chart
import HexPhase

/-! The triangular lattice in the real-linear chart [1, τ]. -/

open Fourth Seventh.Hex
noncomputable section
namespace Eighth.Tri

theorem imag_ne : τ.im ≠ 0 := by
  norm_num [τ]

def chart : Chart where
  toFun z := (z.re:ℂ) + (z.im:ℂ) * τ
  invFun z := ((z.re-z.im*τ.re/τ.im : ℝ):ℂ) + ((z.im / τ.im : ℝ):ℂ)*Complex.I
  map_add' z w := by simp; ring
  map_smul' a z := by simp [Complex.real_smul]; ring
  left_inv z := by
    have := imag_ne
    apply Complex.ext <;> simp <;> field_simp; ring
  right_inv z := by
    have := imag_ne
    apply Complex.ext <;> simp <;> field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem coord (x : Site) :
    put chart x = (x.1:ℂ) + (x.2:ℂ) * τ := by
  change ((embed x).re : ℂ) + ((embed x).im : ℂ) * τ = _
  simp [embed]

theorem relation : τ^2 = τ-1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;> norm_num [sq,τ] <;> nlinarith

theorem product (a b : ℤ) (x : Site) :
    ((a:ℂ) + (b:ℂ)*τ) * put chart x =
      put chart (a*x.1-b*x.2,b*x.1+(a+b)*x.2) := by
  rw [coord,coord]
  dsimp
  push_cast
  linear_combination ((b:ℂ) * (x.2:ℂ)) * relation

theorem preserves (a b : ℤ) : Keeps chart ((a:ℂ) + (b:ℂ)*τ) := by
  intro x
  rw [product]
  change Grid (chart.symm (chart (embed _)))
  rw [chart.symm_apply_apply]
  exact emb_grd _

theorem moves (a b : ℤ) (x : Site) :
    move chart ((a:ℂ) + (b:ℂ)*τ) x = (a*x.1-b*x.2,b*x.1+(a+b)*x.2) := by
  rw [move,product]
  change readSite (chart.symm (chart (embed _))) = _
  rw [chart.symm_apply_apply,read_emb]

theorem keeps_a : Keeps chart α := by simpa [α] using preserves 2 1
theorem keeps_b : Keeps chart β := by simpa [β,sub_eq_add_neg] using preserves 3 (-1)
theorem keeps_c : Keeps chart γ := by simpa [γ,sub_eq_add_neg] using preserves 2 (-1)
theorem keeps_d : Keeps chart δ := by
  convert preserves 1 2 using 1
  norm_num [δ]
  ring
theorem keeps_e : Keeps chart η := by
  convert preserves 3 (-2) using 1
  norm_num [η]
  ring

theorem long :
    1 < ‖α‖ ∧ 1 < ‖β‖ ∧ 1 < ‖γ‖ ∧ 1 < ‖δ‖ ∧ 1 < ‖η‖ := by
  obtain ⟨a,b,c,d,e⟩ := lengths
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith [norm_nonneg α]
  · nlinarith [norm_nonneg β]
  · nlinarith [norm_nonneg γ]
  · nlinarith [norm_nonneg δ]
  · nlinarith [norm_nonneg η]

theorem metric (x : Site) :
    ‖put chart x‖^2 = (x.1:ℝ)^2+(x.1:ℝ)*x.2+(x.2:ℝ)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [coord,Complex.sq_norm]
  norm_num [Complex.normSq_apply,τ]
  linear_combination ((x.2 : ℝ)^2 / 4) * hs

end Eighth.Tri
