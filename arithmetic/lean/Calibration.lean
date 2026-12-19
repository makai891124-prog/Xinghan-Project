import Mathlib
import ResidualPath
open Finset Xinghan.ResidualPath
namespace Xinghan.Calibration
noncomputable section
set_option maxHeartbeats 800000

def units (P U : ℝ) := P / U
def normal (P : ℝ) (X : Finset ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  Real.sqrt P / en X f * f x

theorem measured {X I J : Finset ℕ} {v : ℕ → ℕ → ℝ} {f g : ℕ → ℝ}
    (hf : IsResidual X I v f) (hg : IsResidual X J v g) (s : I ⊆ J)
    {P : ℝ} (p : 0 ≤ P) (a : 0 < en X f) (b : 0 < en X g) :
    en X (normal P X f - normal P X g) =
        units P (en X g) - units P (en X f) := by
  change en X (fun x => Real.sqrt P / en X f * f x - Real.sqrt P / en X g * g x) = _
  rw [rescaled hf hg s]
  unfold units
  field_simp
  rw [Real.sq_sqrt p]
  ring

theorem tensor {X Y : Finset ℕ} {f g : ℕ → ℝ} :
    (∑ t ∈ X ×ˢ Y, (f t.1 * g t.2)^2) = en X f * en Y g := by
  simp only [mul_pow,Finset.sum_product,en,← Finset.mul_sum,← Finset.sum_mul]

theorem paired_witness {X Y I J : Finset ℕ} {v w : ℕ → ℕ → ℝ} {f g : ℕ → ℝ}
    (hf : IsResidual X I v f) (hg : IsResidual Y J w g) :
    ∃ (a b : ℕ → ℝ) (c : ℕ → ℕ → ℝ), en X f * en Y g = ∑ x ∈ X, ∑ y ∈ Y,
      (1 - (∑ i ∈ I, a i * v i x) - (∑ j ∈ J, b j * w j y) +
        (∑ i ∈ I, ∑ j ∈ J, c i j * v i x * w j y))^2 := by
  obtain ⟨a,ha⟩ := hf.1
  obtain ⟨b,hb⟩ := hg.1
  refine ⟨a,b,fun i j => a i * b j, ?_⟩
  rw [← tensor,Finset.sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h : (∑ i ∈ I, ∑ j ∈ J, a i * b j * v i x * w j y) =
      (∑ i ∈ I, a i * v i x) * (∑ j ∈ J, b j * w j y) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h, ha, hb]
  simp only [res]
  ring

theorem paired {X Y I J : Finset ℕ} {v w : ℕ → ℕ → ℝ} {f g : ℕ → ℝ}
    (hf : IsResidual X I v f) (hg : IsResidual Y J w g)
    (a b : ℕ → ℝ) (c : ℕ → ℕ → ℝ) :
    en X f * en Y g ≤ ∑ x ∈ X, ∑ y ∈ Y,
      (1 - (∑ i ∈ I, a i * v i x) - (∑ j ∈ J, b j * w j y) +
        (∑ i ∈ I, ∑ j ∈ J, c i j * v i x * w j y))^2 := by
  let t (x y : ℕ) := 1 - (∑ i ∈ I, a i * v i x) - (∑ j ∈ J, b j * w j y) +
        (∑ i ∈ I, ∑ j ∈ J, c i j * v i x * w j y)
  have u (x : ℕ) : ∑ y ∈ Y, g y * t x y = (∑ y ∈ Y, g y) * res v I a x := by
    have e (y : ℕ) : t x y = res v I a x - ∑ j ∈ J,
        (b j - ∑ i ∈ I, c i j * v i x) * w j y := by
      simp only [t,res,sub_mul,sum_sub_distrib,sum_mul]
      rw [Finset.sum_comm (s:=I) (t:=J)]
      ring
    simp_rw [e,mul_sub]
    rw [sum_sub_distrib,sum_mul]
    have zero : (∑ y ∈ Y, g y * ∑ j ∈ J,
        (b j - ∑ i ∈ I, c i j * v i x) * w j y) = 0 := by
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      apply sum_eq_zero
      intro j hj
      simp_rw [mul_left_comm (g _) (b j - _)]
      rw [← mul_sum,show ∑ y ∈ Y, g y * w j y = 0 from hg.2 j hj,mul_zero]
    rw [zero,sub_zero]
  have eq : (∑ x ∈ X, ∑ y ∈ Y, f x * g y * t x y) = en X f * en Y g := by
    have z : ∑ y ∈ Y, g y = en Y g := by
      obtain ⟨d,hd⟩ := hg.1
      have za := annihilate hg (Subset.refl _) d
      rw [← hd] at za
      exact za.symm.trans (shared hg hg (Subset.refl _))
    simp_rw [mul_assoc (f _),← mul_sum,u,z,mul_left_comm (f _) (en Y g)]
    rw [← mul_sum,mul_comm]
    change ip X f (res v I a) * _ = _
    rw [annihilate hf (Subset.refl _)]
    obtain ⟨d,hd⟩ := hf.1
    have za := annihilate hf (Subset.refl _) d
    rw [← hd] at za
    rw [← za,shared hf hf (Subset.refl _)]
  have sq : (∑ x ∈ X, ∑ y ∈ Y, (f x * g y)^2) = en X f * en Y g := by
    simpa only [Finset.sum_product] using (tensor (X:=X) (Y:=Y) (f:=f) (g:=g))
  have kk : (∑ x ∈ X, ∑ y ∈ Y, (2*(f x * g y * t x y) - (f x * g y)^2)) ≤
      ∑ x ∈ X, ∑ y ∈ Y, (t x y)^2 := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    nlinarith [sq_nonneg (t x y - f x * g y)]
  simp only [sum_sub_distrib,← mul_sum,eq,sq] at kk
  change _ ≤ ∑ x ∈ X, ∑ y ∈ Y, (t x y)^2
  linarith only [kk]

theorem tensor_log {P Q U V : ℝ} (p : 0 < P) (q : 0 < Q) (u : 0 < U) (v : 0 < V) :
    Real.log (units (P*Q) (U*V)) = Real.log (units P U) + Real.log (units Q V) := by
  unfold units
  rw [mul_div_mul_comm, Real.log_mul (by positivity) (by positivity)]

theorem serial {U V W : ℝ} (u : 0 < U) (v : 0 < V) (w : 0 < W) :
    Real.log (U/V) + Real.log (V/W) = Real.log (U/W) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

theorem one_bit (q : ℝ) (h : 2 < q) :
    units (q-1) (q-2) - 1 = 1/(q-2) ∧
    2 + 1 / (units (q-1) (q-2) - 1) = q := by
  have e : units (q-1) (q-2) - 1 = 1/(q-2) := by
    unfold units
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [e,one_div,one_div,inv_inv]
  ring

def shift {α : Type} [AddGroup α] (x t : α) : Prop := x + t = 0

theorem trace_injective {α : Type} [AddGroup α] {x y : α}
    (h : ∀ t, shift x t ↔ shift y t) : x = y := by
  have m := (h (-x)).mp (add_neg_cancel x)
  exact (sub_eq_zero.mp (show y - x = 0 by rw [sub_eq_add_neg]; exact m)).symm

theorem missed {α : Type} [AddGroup α] {x y : α} {T : Set α}
    (hx : -x ∉ T) (hy : -y ∉ T) : ∀ t ∈ T, shift x t ↔ shift y t := by
  intro t h
  constructor
  · intro a
    exact (hx ((eq_neg_of_add_eq_zero_right a) ▸ h)).elim
  · intro a
    exact (hy ((eq_neg_of_add_eq_zero_right a) ▸ h)).elim
end
end Xinghan.Calibration
