import Mathlib
open Finset ComplexConjugate

namespace Xinghan.Dilate
abbrev G (n : ℕ) := (ZMod n)ˣ
abbrev Ch (n : ℕ) := DirichletCharacter ℂ n
variable {n : ℕ} [NeZero n]

noncomputable def ft (S : Finset (G n)) (χ : Ch n) : ℂ :=
  ∑ x ∈ S, χ (x : ZMod n)

omit [NeZero n] in
theorem ft_one (S : Finset (G n)) : ft S 1 = S.card := by
  simp [ft, MulChar.one_apply_coe]

omit [NeZero n] in
theorem char_norm (χ : Ch n) (x : G n) : ‖χ x‖ = 1 :=
  DirichletCharacter.unit_norm_eq_one χ x

omit [NeZero n] in
theorem conj_inv (χ : Ch n) (x : G n) :
    conj (χ x) = χ ((x : ZMod n)⁻¹) := by
  have a : (χ x) * conj (χ x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,char_norm]
    norm_num
  have b : (χ x) * χ ((x : ZMod n)⁻¹) = 1 := by
    rw [← map_mul,mul_comm,(ZMod.inv_mul_eq_one_of_isUnit x.isUnit _).mpr rfl,map_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul (a.trans_ne one_ne_zero)) (a.trans b.symm)

theorem orth (x y : G n) :
    ∑ χ : Ch n, conj (χ x) * χ y = if x = y then (n.totient : ℂ) else 0 := by
  simp_rw [conj_inv]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit]
  simp only [Units.val_inj]

theorem parseval (S : Finset (G n)) :
    ∑ χ : Ch n, ‖ft S χ‖^2 = (n.totient : ℝ) * S.card := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  calc
    _ = ∑ χ : Ch n, conj (ft S χ) * ft S χ := by
      refine sum_congr rfl fun χ _ => ?_
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ χ : Ch n, conj (χ x) * χ y := by
      simp only [ft,map_sum,mul_sum,sum_mul]
      rw [sum_comm (s:=S) (t:=S),sum_comm (s:=univ) (t:=S)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [orth]
      simp [mul_comm]

def hits (P R : Finset (G n)) (a : G n) :=
  (R.filter (fun r => a*r ∈ P)).card

theorem correlation (P R B : Finset (G n)) :
    (∑ χ : Ch n, conj (ft P χ) * ft B χ * ft R χ) =
    (n.totient : ℂ) * (∑ a ∈ B, (hits P R a : ℂ)) := by
  calc
    _ = ∑ χ : Ch n, ∑ a ∈ B, ∑ r ∈ R, ∑ p ∈ P, conj (χ p) * χ (↑(a*r) : ZMod n) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [ft,ft,ft,map_sum,mul_sum (s:=B),sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_mul,Units.val_mul,map_mul,mul_assoc]
    _ = ∑ a ∈ B, ∑ r ∈ R, ∑ p ∈ P, if p = a*r then (n.totient:ℂ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun p _ => orth p (a*r)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [sum_ite_eq']
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

end Xinghan.Dilate
