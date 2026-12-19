import Mathlib

namespace Xinghan.QuarticAxes
open Finset Polynomial

/- The index of each coordinate is itself a distinct prime slope. -/
noncomputable def axis (u : ℕ → ℤ) (i : ℕ) : ℤ[X] := C (u i) + C (i : ℤ) * X

noncomputable def poly (u : ℕ → ℤ) (A : Finset ℕ) : ℤ[X] := ∏ i ∈ A, axis u i

variable {A B : Finset ℕ}

theorem small_degree (u : ℕ → ℤ) (i : ℕ) : (axis u i).natDegree ≤ 1 := by
  rw [axis, natDegree_C_add]
  simpa using (natDegree_C_mul_X_pow_le (i:ℤ) 1)

theorem four (u : ℕ → ℤ) (ha : A.card = 4) :
    (poly u A).natDegree ≤ 4 ∧ (poly u A).coeff 4 = ↑(∏ i ∈ A, i) := by
  constructor
  · apply le_trans (natDegree_prod_le (s:=A) (axis u))
    simpa [ha] using sum_le_sum (s:=A) (fun i _ => small_degree u i)
  · have h := coeff_prod_of_natDegree_le (s:=A) (axis u) 1 (fun i _ => small_degree u i)
    have step (i : ℕ) : (axis u i).coeff 1 = (i : ℤ) := by
      rw [axis,coeff_add,coeff_C,coeff_mul_X]
      simp
    simpa only [poly,ha,mul_one,step,Nat.cast_prod] using h

theorem separate (u : ℕ → ℤ) (ha : A.card = 4) (hb : B.card = 4)
    (pa : ∀ i ∈ A, Nat.Prime i) (pb : ∀ i ∈ B, Nat.Prime i) (ne : A ≠ B) :
    (poly u A - poly u B).natDegree = 4 ∧
    (poly u A - poly u B).leadingCoeff =
       (↑(∏ i ∈ A, i) : ℤ) - ↑(∏ i ∈ B, i) := by
  obtain ⟨la,ca⟩ := four u ha
  obtain ⟨lb,cb⟩ := four u hb
  have diff : (∏ i ∈ A, i) ≠ ∏ i ∈ B, i := by
    intro e
    apply ne
    exact (Nat.primeFactors_prod pa).symm.trans
      ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod pb))
  have d : (poly u A - poly u B).natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact le_trans (natDegree_sub_le _ _) (max_le la lb)
    rw [coeff_sub,ca,cb,sub_ne_zero]
    exact_mod_cast diff
  exact ⟨d,by rw [leadingCoeff,d,coeff_sub,ca,cb]⟩

/- h is used in the first two substitutions, g in the third, k in the fourth. -/
def Good {p : ℕ} (n a b c d h g k : ZMod p) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ g ≠ 0 ∧ k ≠ 0 ∧
  a*b*c*d ≠ n ∧ h*b*c*d ≠ n ∧ a*h*c*d ≠ n ∧ a*b*g*d ≠ n ∧ a*b*c*k ≠ n

variable {p : ℕ} [Fact p.Prime]

theorem ones (n : ZMod p) (hne : n ≠ 1) : Good n 1 1 1 1 1 1 1 := by
  simp [Good,hne.symm]

private theorem two_ok (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have h : ((2 : ℕ) : ZMod p) ≠ 0 :=
    fun e => (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp e))
  norm_num at h
  exact h

theorem one_free (n : ZMod p) (hp : 3 ≤ p) :
    ∃ a b c d h k, Good n a b c d h h k := by
  by_cases he : n = 1
  · refine ⟨1,1,1,2,1,2,?_⟩
    have h21 : (2:ZMod p) ≠ 1 := by
      intro e
      apply one_ne_zero (α:=ZMod p)
      linear_combination e
    simp [Good,he,h21,two_ok hp]
  exact ⟨1,1,1,1,1,1,ones n he⟩

theorem common (n : ZMod p) (hp : 5 ≤ p) :
    ∃ a b c d h, Good n a b c d h h h := by
  by_cases he : n = 1
  · refine ⟨2,2,1,1,1,?_⟩
    have h21 : (2:ZMod p) ≠ 1 := by
      intro e
      apply one_ne_zero (α:=ZMod p)
      linear_combination e
    have h3 : ((3:ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by decide) h
      omega
    have h22 : (2:ZMod p)*2 ≠ 1 := by
      intro e
      apply h3
      norm_num
      linear_combination e
    simp [Good,he,h21,two_ok (p:=p) (by omega),h22]
  exact ⟨1,1,1,1,1,ones n he⟩

theorem mod_three (n : ZMod 3) :
    (∃ a b c d h, Good n a b c d h h h) ↔ n ≠ 1 := by
  constructor
  · rintro ⟨a,b,c,d,h,ha,hb,hc,hd,hh,_,_,e1,e2,e3,e4,e5⟩ he
    subst n
    have odd : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = -1 := by decide
    have unit : ∀ x : ZMod 3, x ≠ 0 → x^4 = 1 := by decide
    have eq : (a*b*c*d)*(h*b*c*d)*(a*h*c*d)*(a*b*h*d)*(a*b*c*h) =
        a^4*b^4*c^4*d^4*h^4 := by ring
    rw [odd _ (by simp [ha,hb,hc,hd]) e1, odd _ (by simp [hh,hb,hc,hd]) e2,
      odd _ (by simp [ha,hh,hc,hd]) e3, odd _ (by simp [ha,hb,hh,hd]) e4,
      odd _ (by simp [ha,hb,hc,hh]) e5, unit a ha,unit b hb,unit c hc,unit d hd,unit h hh] at eq
    exact (by decide : ¬ ((-1:ZMod 3)* -1 * -1 * -1 * -1 = 1*1*1*1*1)) eq
  intro he
  exact ⟨1,1,1,1,1,ones n he⟩

#print axioms separate
#print axioms ones
#print axioms one_free
#print axioms common
#print axioms mod_three
end Xinghan.QuarticAxes

