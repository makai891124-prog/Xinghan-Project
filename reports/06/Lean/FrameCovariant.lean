import UnitFrame

/-!
Covariance under integer changes of chart. The four unit states determine
the operation up to sign, even if no particular unit has been labelled.
-/
open Fourth
namespace Sixth.Frame

theorem transport_det (T : Site ≃+ Site) (x y : Site) :
    det (T x) (T y) = det (T (1,0)) (T (0,1)) * det x y := by
  have he (v : Site) : T v = v.1 • T (1,0) + v.2 • T (0,1) := by
    rw [← map_zsmul,← map_zsmul,← map_add]
    congr 1
    ext <;> simp
  rw [he x,he y,change_index]
  rfl

theorem det_invariant (T : Site ≃+ Site) (x y : Site) :
    |det (T x) (T y)| = |det x y| := by
  have ht : |det (T (1,0)) (T (0,1))| = 1 := by
    apply Int.isUnit_iff_abs_eq.mp
    apply isUnit_of_dvd_one
    refine ⟨det (T.symm (1,0)) (T.symm (0,1)),?_⟩
    rw [← transport_det,T.apply_symm_apply,T.apply_symm_apply]
    decide
  rw [transport_det,abs_mul,ht,one_mul]

variable (J : Site →+ Site)

theorem index_covariant (K : Site →+ Site) (T : Site ≃+ Site)
    (h : ∀ x, K (T x) = T (J x)) (x : Site) :
    index K (T x) = index J x := by
  rw [index,index,h,det_invariant]

theorem index_sign (x : Site) : index (-J) x = index J x := by
  have he : det x ((-J) x) = -det x (J x) := by
    simp [det]
    ring
  rw [index,index,he,abs_neg]

variable (hJ : ∀ x, J (J x) = -x)
include hJ

theorem index_turn (x : Site) : index J (J x) = index J x := by
  simpa using index_formula J hJ x 0 1

theorem index_zero (x : Site) : index J x = 0 ↔ x = 0 := by
  obtain ⟨u,gen,_,form⟩ := intrinsic_cross J hJ
  constructor
  · intro h
    obtain ⟨a,b,hx⟩ := gen x
    rw [hx,form] at h
    have ha : a = 0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    simp [hx,ha,hb]
  · rintro rfl
    simp [index,det]

theorem parallelogram (x y : Site) :
    index J (x+y) + index J (x-y) = 2 * (index J x + index J y) := by
  obtain ⟨u,gen,_,form⟩ := intrinsic_cross J hJ
  obtain ⟨a,b,rfl⟩ := gen x
  obtain ⟨c,d,rfl⟩ := gen y
  have hadd : (a • u + b • J u) + (c • u + d • J u) =
      (a+c) • u + (b+d) • J u := by rw [add_smul,add_smul]; abel
  have hsub : (a • u + b • J u) - (c • u + d • J u) =
      (a-c) • u + (b-d) • J u := by rw [sub_smul,sub_smul]; abel
  rw [hadd,hsub,form,form,form,form]
  ring

/-- Even one-sided inclusion between the unit sets forces agreement
of the turns up to reversing the orientation. -/
theorem axes_identify (K : Site →+ Site) (hK : ∀ x, K (K x) = -x)
    (h : ∀ x, index J x = 1 → index K x = 1) : K = J ∨ K = -J := by
  obtain ⟨u,hu⟩ := unit_exists J hJ
  have gen := (generate_iff J u).mpr hu
  have hk := h (J u) ((index_turn J hJ u).trans hu)
  rcases (unit_forms K hK u (h u hu) (J u)).mp hk with hp|hp|hp|hp
  · unfold index at hu
    rw [hp] at hu
    simp [det,mul_comm] at hu
  · left
    have hku : K (J u) = J (J u) := by rw [hJ,hp,hK]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,b,rfl⟩ := gen x
    simp only [map_add,map_zsmul,hku,hp.symm]
  · unfold index at hu
    rw [hp] at hu
    simp [det,mul_comm] at hu
  · right
    have hku : K (J u) = -J (J u) := by rw [hJ,hp,map_neg,hK]
    have hpu : K u = -J u := by rw [hp,neg_neg]
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,b,rfl⟩ := gen x
    simp only [AddMonoidHom.neg_apply,map_add,map_zsmul,hku,hpu,smul_neg]

theorem same_index_iff (K : Site →+ Site) (hK : ∀ x, K (K x) = -x) :
    (∀ x, index K x = index J x) ↔ K = J ∨ K = -J := by
  constructor
  · intro h
    exact axes_identify J hJ K hK (fun x hx => (h x).trans hx)
  · rintro (rfl|rfl)
    · exact fun _ => rfl
    · exact index_sign J

end Sixth.Frame

