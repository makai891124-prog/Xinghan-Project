import Integer

/-!
An additive operation J satisfying J² = -I determines four primitive unit
directions in a free rank-two lattice. Determinants below are integer indices.
No positive form or ambient norm enters the choice of the directions.
-/
open Fourth
namespace Sixth.Frame

def det (x y : Site) : ℤ := x.1*y.2 - x.2*y.1

variable (J : Site →+ Site)

/-- The unsigned index of a nondegenerate candidate frame, zero for a
degenerate pair. -/
def index (u : Site) : ℤ := |det u (J u)|

def Generates (u : Site) : Prop := ∀ v : Site, ∃ a b : ℤ, v = a • u + b • J u

theorem cramer (x y v : Site) :
    (det x y) • v = (det v y) • x + (det x v) • y := by
  ext <;> simp [det,zsmul_eq_mul] <;> ring

theorem change_index (x y : Site) (a b c d : ℤ) :
    det (a • x + b • y) (c • x + d • y) = det x y * (a*d-b*c) := by
  simp [det,zsmul_eq_mul]
  ring

theorem generate_iff (u : Site) : Generates J u ↔ index J u = 1 := by
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := h (1,0)
    obtain ⟨c,d,hf⟩ := h (0,1)
    apply Int.isUnit_iff_abs_eq.mp
    apply isUnit_of_dvd_one
    refine ⟨a*d-b*c,?_⟩
    rw [← change_index,← he,← hf]
    decide
  · intro h v
    unfold index at h
    have ht := cramer u (J u) v
    rcases le_total 0 (det u (J u)) with hD|hD
    · rw [abs_of_nonneg hD] at h
      rw [h,one_smul] at ht
      exact ⟨_,_,ht⟩
    · rw [abs_of_nonpos hD] at h
      rw [show det u (J u) = -1 by omega, neg_one_smul] at ht
      exact ⟨-det v (J u), -det u v, by rw [neg_smul,neg_smul,← neg_add,← ht,neg_neg]⟩

theorem rounded_coeff {D : ℤ} (hD : D ≠ 0) (a : ℤ) :
    ∃ q : ℤ, |2 * (a - q*D)| ≤ |D| := by
  have h := Int.ediv_mul_add_emod a D
  have hn := Int.emod_nonneg a hD
  have hl := Int.emod_lt_abs a hD
  by_cases ht : 2 * (a % D) ≤ |D|
  · refine ⟨a / D,abs_le.mpr ?_⟩
    omega
  · refine ⟨a / D + D.sign,abs_le.mpr ?_⟩
    rw [add_mul, Int.sign_mul_self, Int.natCast_natAbs]
    omega

variable (hJ : ∀ x, J (J x) = -x)
include hJ

theorem first_nonzero : det (1,0) (J (1,0)) ≠ 0 := by
  intro h
  simp [det] at h
  let a := (J (1,0)).1
  have he : J (1,0) = a • ((1,0) : Site) := by ext <;> simp [a,h]
  have hj := hJ (1,0)
  rw [he,map_zsmul,he] at hj
  have ht := congrArg Prod.fst hj
  simp at ht
  nlinarith [sq_nonneg a]

theorem index_formula (u : Site) (a b : ℤ) :
    index J (a • u + b • J u) = index J u * (a^2+b^2) := by
  have h : J (a • u + b • J u) = (-b) • u + a • J u := by
    rw [map_add,map_zsmul,map_zsmul,hJ,smul_neg,neg_smul,add_comm]
  unfold index
  rw [h,change_index,abs_mul,show a*a-b*(-b) = a^2+b^2 by ring,
    abs_of_nonneg (by positivity : 0 ≤ a^2+b^2)]

theorem index_scaled (u : Site) (D : ℤ) :
    index J (D • u) = index J u * D^2 := by
  simpa using index_formula J hJ u D 0

theorem least_exists :
    ∃ u : Site, 0 < index J u ∧ ∀ v : Site, 0 < index J v → index J u ≤ index J v := by
  classical
  have h : ∃ n : ℕ, ∃ u : Site, 0 < index J u ∧ (index J u).natAbs = n :=
    ⟨_,(1,0),abs_pos.mpr (first_nonzero J hJ),rfl⟩
  obtain ⟨u,hu,he⟩ := Nat.find_spec h
  refine ⟨u,hu,fun v hv => ?_⟩
  have hl := Nat.find_min' h (m := (index J v).natAbs) ⟨v,hv,rfl⟩
  omega

theorem least_generates (u : Site) (hu : 0 < index J u)
    (hleast : ∀ v : Site, 0 < index J v → index J u ≤ index J v) :
    Generates J u := by
  let D := det u (J u)
  have hD : D ≠ 0 := abs_pos.mp hu
  intro v
  let A := det v (J u)
  let B := det u v
  obtain ⟨a,ha⟩ := rounded_coeff hD A
  obtain ⟨b,hb⟩ := rounded_coeff hD B
  let r := A - a*D
  let t := B - b*D
  let w := v - (a • u + b • J u)
  have he : D • w = r • u + t • J u := by
    have hc : D • v = A • u + B • J u := cramer u (J u) v
    unfold w r t
    rw [smul_sub,hc,smul_add,smul_smul,smul_smul,sub_smul,sub_smul,mul_comm a D,mul_comm b D]
    abel
  have hdet : index J u * index J w = r^2 + t^2 := by
    have hsq : (index J u)^2 = D^2 := sq_abs _
    apply mul_left_cancel₀ hu.ne'
    rw [← mul_assoc,← sq,hsq,mul_comm,← index_scaled J hJ w D,he,index_formula J hJ]
  have hsmall : 2 * index J w ≤ index J u := by
    apply le_of_mul_le_mul_left _ hu
    have h₁ : (2*r)^2 ≤ (index J u)^2 := sq_le_sq.mpr
      (by simpa only [abs_of_pos hu] using (show |2*r| ≤ index J u from ha))
    have h₂ : (2*t)^2 ≤ (index J u)^2 := sq_le_sq.mpr
      (by simpa only [abs_of_pos hu] using (show |2*t| ≤ index J u from hb))
    linarith
  have hzero : index J w = 0 := by
    have hn : 0 ≤ index J w := abs_nonneg _
    by_contra h
    have hm := hleast w (by omega)
    omega
  rw [hzero,mul_zero] at hdet
  have hr : r = 0 := by nlinarith [sq_nonneg r,sq_nonneg t]
  have ht : t = 0 := by nlinarith [sq_nonneg r,sq_nonneg t]
  rw [hr,ht,zero_smul,zero_smul,add_zero] at he
  have hw : w = 0 := (smul_right_inj hD).mp (he.trans (smul_zero _).symm)
  exact ⟨a,b,sub_eq_zero.mp hw⟩

theorem unit_exists : ∃ u : Site, index J u = 1 := by
  obtain ⟨u,hu,hm⟩ := least_exists J hJ
  exact ⟨u,(generate_iff J u).mp (least_generates J hJ u hu hm)⟩

theorem unit_forms (u : Site) (hu : index J u = 1) (v : Site) :
    index J v = 1 ↔ v = u ∨ v = J u ∨ v = -u ∨ v = -J u := by
  constructor
  · intro hv
    obtain ⟨a,b,he⟩ := (generate_iff J u).mpr hu v
    rw [he,index_formula J hJ,hu,one_mul] at hv
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
      have h1 : -1 ≤ a := by nlinarith [sq_nonneg b]
      have h2 : a ≤ 1 := by nlinarith [sq_nonneg b]
      omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
      have h1 : -1 ≤ b := by nlinarith [sq_nonneg a]
      have h2 : b ≤ 1 := by nlinarith [sq_nonneg a]
      omega
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      norm_num at hv <;> simp [he]
  · have hj : index J (J u) = 1 := by
      simpa [hu] using index_formula J hJ u 0 1
    rintro (rfl|rfl|rfl|rfl)
    · exact hu
    · exact hj
    · simpa [hu] using index_formula J hJ u (-1) 0
    · simpa [hu] using index_formula J hJ u 0 (-1)

theorem intrinsic_cross :
    ∃ u : Site, Generates J u ∧
      (∀ v, index J v = 1 ↔ v = u ∨ v = J u ∨ v = -u ∨ v = -J u) ∧
      ∀ a b : ℤ, index J (a • u + b • J u) = a^2+b^2 := by
  obtain ⟨u,hu⟩ := unit_exists J hJ
  refine ⟨u,(generate_iff J u).mpr hu,unit_forms J hJ u hu,fun a b => ?_⟩
  rw [index_formula J hJ,hu,one_mul]

end Sixth.Frame

