import Response

/-!
Two observational tests for an integral quarter turn.
The test sites in the first criterion need not be metric unit vectors.
Surjectivity rules out loss of lattice states under the unmodified operation.
-/
open Fourth Sixth.Response
namespace Seventh.Turn

def plus (T : Op) (m : ℤ) : Op := m • (1 : Op) + T
def minus (T : Op) (m : ℤ) : Op := m • (1 : Op) - T

def returns (A : Op) (x : Site) : Prop := ∃ k : ℤ, A x = k • x

def three (A : Op) : Prop :=
  returns A (1,0) ∧ returns A (0,1) ∧ returns A (1,1)

theorem three_iff (A : Op) : three A ↔ ∃ k : ℤ, A = k • (1 : Op) := by
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨k,hk⟩⟩
    have he : ((1,1) : Site) = (1,0)+(0,1) := by decide
    rw [he,map_add,ha,hb] at hk
    have hx := congrArg Prod.fst hk
    have hy := congrArg Prod.snd hk
    simp at hx hy
    subst a
    subst b
    exact ⟨k,columns_ext ha hb⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨k,rfl⟩,⟨k,rfl⟩,⟨k,rfl⟩⟩

private theorem right_mul (T : Op) (m : ℤ) : T * (m • (1 : Op)) = m • T := by
  apply AddMonoidHom.ext
  intro x
  exact map_zsmul T m x

theorem opposite (T : Op) (m : ℤ) :
    plus T m * minus T m = m^2 • (1 : Op) - T^2 := by
  unfold plus minus
  rw [add_mul,mul_sub,mul_sub,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    right_mul,← mul_smul,← sq,← sq]
  abel

theorem opposite_rev (T : Op) (m : ℤ) :
    minus T m * plus T m = plus T m * minus T m := by
  rw [opposite]
  unfold plus minus
  rw [sub_mul,mul_add,mul_add,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    right_mul,← mul_smul,← sq,← sq]
  abel

theorem three_square (T : Op) (m : ℤ) :
    three (plus T m * minus T m) ↔ ∃ d : ℤ, T^2 = d • (1 : Op) := by
  rw [three_iff,opposite]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨m^2-k,?_⟩
    rw [sub_smul,← hk]
    abel
  · rintro ⟨d,hd⟩
    exact ⟨m^2-d,by rw [hd,sub_smul]⟩

theorem det_unit {T : Op} (hs : Function.Surjective T) : det T = 1 ∨ det T = -1 := by
  obtain ⟨x,hx⟩ := hs (1,0)
  obtain ⟨y,hy⟩ := hs (0,1)
  have h : det T * (x.1*y.2-y.1*x.2) = 1 := by
    have he : (T x).1 * (T y).2 - (T y).1 * (T x).2 = 1 := by rw [hx,hy];decide
    rw [columns T x,columns T y] at he
    unfold det
    simp at he
    linear_combination he
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,h.symm⟩)

theorem square_surj {T : Op} (h : T^2 = -1) : Function.Surjective T := by
  intro x
  refine ⟨-T x,?_⟩
  rw [map_neg]
  change -((T^2) x) = x
  rw [h]
  exact neg_neg _

theorem square_trace {T : Op} (h : T^2 = -1) : det T = 1 ∧ tr T = 0 := by
  have hv : (tr T)^2 - 2*det T = -2 := by
    have he := congrArg tr h
    rw [cayley] at he
    have hx (A B : Op) : tr (A-B) = tr A-tr B := by
      have h1 (x : Site) : (A-B) x = A x - B x := rfl
      simp [tr,h1]
      ring
    rw [hx,tr_scaled,tr_scaled] at he
    have h1 : tr (1:Op) = 2 := rfl
    have h2 : tr (-1:Op) = -2 := rfl
    rw [h1,h2] at he
    linarith
  rcases det_unit (square_surj h) with h'|h'
  · exact ⟨h', by nlinarith⟩
  · nlinarith [sq_nonneg (tr T)]

theorem det_plus (T : Op) (m : ℤ) : det (plus T m) = m^2 + m * tr T + det T := by
  have he (x : Site) : plus T m x = m • x + T x := rfl
  simp [det,tr,he]
  ring

theorem det_minus (T : Op) (m : ℤ) : det (minus T m) = m^2 - m * tr T + det T := by
  have he (x : Site) : minus T m x = m • x - T x := rfl
  simp [det,tr,he]
  ring

theorem det_inj {T : Op} (h : det T ≠ 0) : Function.Injective T := by
  intro x y hxy
  have hv : det T • x = det T • y := by
    rw [columns T x,columns T y] at hxy
    have ha := congrArg Prod.fst hxy
    have hb := congrArg Prod.snd hxy
    simp at ha hb
    apply Prod.ext
    · change det T * x.1 = det T * y.1
      unfold det
      linear_combination (T (0,1)).2*ha - (T (0,1)).1*hb
    · change det T * x.2 = det T * y.2
      unfold det
      linear_combination (T (1,0)).1*hb - (T (1,0)).2*ha
  exact (smul_right_inj h).mp hv

theorem both_injective {T : Op} (h : T^2 = -1) (m : ℤ) :
    Function.Injective (plus T m) ∧ Function.Injective (minus T m) := by
  obtain ⟨hd,ht⟩ := square_trace h
  constructor
  · apply det_inj
    rw [det_plus,ht,hd]
    nlinarith [sq_nonneg m]
  · apply det_inj
    rw [det_minus,ht,hd]
    nlinarith [sq_nonneg m]

theorem not_involution {T : Op} (hp : Function.Injective (plus T 1))
    (hn : Function.Injective (minus T 1)) : T^2 ≠ 1 := by
  intro h
  have hinj := hp.comp hn
  have hz : plus T 1 * minus T 1 = 0 := by rw [opposite,h];simp
  have eq : ((1,0) : Site) = 0 := by
    apply hinj
    change (plus T 1 * minus T 1) _ = (plus T 1 * minus T 1) _
    rw [hz];rfl
  exact (by decide : ((1,0) : Site) ≠ 0) eq

theorem return_law (T : Op) (m : ℤ) :
    T^2 = -1 ↔ Function.Surjective T ∧
      Function.Injective (plus T 1) ∧ Function.Injective (minus T 1) ∧
      three (plus T m * minus T m) := by
  rw [three_square]
  constructor
  · intro h
    exact ⟨square_surj h,(both_injective h 1).1,(both_injective h 1).2,-1,by simp [h]⟩
  · rintro ⟨hs,hp,hn,d,hd⟩
    have hd' : Function.Surjective (T^2 : Op) := hs.comp hs
    rw [hd] at hd'
    obtain ⟨x,hx⟩ := hd' (1,0)
    change d • x = ((1,0) : Site) at hx
    have he : d * x.1 = 1 := by simpa using congrArg Prod.fst hx
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨_,he.symm⟩) with hu|hu
    · exact (not_involution hp hn (by simpa [hu] using hd)).elim
    · simpa [hu] using hd

theorem calibrated_return {T : Op} (h : T^2 = -1) (m : ℤ) :
    plus T m * minus T m = (m^2+1) • (1:Op) := by
  rw [opposite,h,sub_neg_eq_add]
  apply AddMonoidHom.ext
  intro x
  change m^2 • x + x = (m^2+1) • x
  simp [add_smul]

theorem balance_identity (T : Op) {m : ℤ} (hm : m ≠ 0) :
    |det (plus T m)| = |det (minus T m)| ↔ tr T = 0 ∨ det T = -m^2 := by
  rw [det_plus,det_minus,abs_eq_abs]
  constructor
  · rintro (h|h)
    · have hx : m * tr T = 0 := by linarith
      exact Or.inl ((mul_eq_zero.mp hx).resolve_left hm)
    · right
      linarith
  · rintro (h|h)
    · left;rw [h];ring
    · right;rw [h];ring

theorem balance_law (T : Op) {m : ℤ} (hm : 1 < m^2) :
    T^2 = -1 ↔ Function.Surjective T ∧ Function.Injective (plus T 1) ∧
       |det (plus T m)| = |det (minus T m)| := by
  have hm' : m ≠ 0 := by intro h;rw [h] at hm;norm_num at hm
  rw [balance_identity T hm']
  constructor
  · intro h
    exact ⟨square_surj h,(both_injective h 1).1,Or.inl (square_trace h).2⟩
  · rintro ⟨hs,hp,he⟩
    have hd := det_unit hs
    have ht : tr T = 0 := he.resolve_right (by omega)
    rw [cayley,ht,zero_zsmul,zero_sub]
    rcases hd with h|h
    · rw [h,one_zsmul]
    have hh : T^2 = 1 := by simp [cayley,ht,h]
    have hv : T = 1 := by
      apply AddMonoidHom.ext
      intro x
      apply hp
      change (1:ℤ) • T x + (T^2 : Op) x = (1:ℤ) • x + T x
      rw [one_zsmul,one_zsmul,hh,AddMonoid.End.one_apply,add_comm]
    rw [hv] at ht
    exact absurd ht (by decide)

end Seventh.Turn
