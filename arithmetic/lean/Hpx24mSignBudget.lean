import Mathlib
import Conjectures.Goldbach.Hpx24mSignCut

open Finset

namespace HpxBudget

private theorem nonneg {n : ℕ} (A : Fin n → Fin n → ℚ)
    (hs : ∀ i j, A i j = A j i) (w y : Fin n → ℚ)
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 ≤ y i)
    (hb : ∀ i, ∑ j ∈ univ.erase i, max (-A i j) 0 * w j ≤ A i i * w i) :
    0 ≤ ∑ i, ∑ j, y i * A i j * y j := by
  let t := fun i => y i / w i
  let b := fun i j => if i = j then (0:ℚ) else max (-A i j) 0
  let f := fun i j => b i j * w i * w j * (t i)^2
  have et (i) : t i * w i = y i := div_mul_cancel₀ _ (hw i).ne'
  have ef (i) : f i i = 0 := by simp [f,b]
  have row (i) : ∑ j, f i j ≤ y i * A i i * y i := by
    rw [← add_sum_erase _ _ (mem_univ i),ef,zero_add]
    calc
      _ = (∑ j ∈ univ.erase i, max (-A i j) 0 * w j) * (w i * (t i)^2) := by
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        simp only [f,b,ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
        ring
      _ ≤ (A i i * w i) * (w i * (t i)^2) :=
        mul_le_mul_of_nonneg_right (hb i) (mul_nonneg (hw i).le (sq_nonneg _))
      _ = _ := by rw [← et i]; ring
  have edge (i j) (ne : i ≠ j) : 0 ≤ 2*(y i * A i j * y j) + (f i j + f j i) := by
    have e : b j i = b i j := by simp [b,ne,ne.symm,hs j i]
    have h : 0 ≤ b i j := by simp [b,ne]
    have g : 0 ≤ A i j + b i j := by
      simp only [b,ite_eq_right ne]
      linarith only [le_max_left (-A i j) 0]
    have d := mul_nonneg (mul_nonneg g (hy i)) (hy j)
    rw [← et i,← et j] at d
    unfold f
    rw [e,← et i,← et j]
    linarith only [d,mul_nonneg (mul_nonneg (mul_nonneg h (hw i).le) (hw j).le)
      (sq_nonneg (t i-t j))]
  have q (i) : (∑ j, f i j) ≤
      ∑ j, (2 * (y i * A i j * y j) + (f i j + f j i)) - ∑ j, f i j := by
    rw [le_sub_iff_add_le]
    refine (add_le_add (row i) (row i)).trans ?_
    rw [← add_sum_erase _ _ (mem_univ i),ef]
    have h := sum_nonneg (s:=univ.erase i) (fun j hj => edge i j (Ne.symm (mem_erase.mp hj).1))
    linarith only [h]
  have g := sum_le_sum (s:=univ) fun i _ => q i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at g
  rw [sum_comm (f:=fun i j => f j i)] at g
  linarith only [g]

end HpxBudget

theorem Conjectures.Goldbach.Hpx24mSignBudget : (by
  classical
  exact
    ∀ (n : ℕ) (H : Fin n → Fin n → ℚ),
      (∀ i j, H i j = H j i) →
      let q := fun (x : Fin n → ℚ) => ∑ i, ∑ j, x i * H i j * x j
      let h := fun (s : Fin n → Bool) (i j : Fin n) => if s i = s j then H i j else -H i j
      let conn := fun (s : Fin n → Bool) =>
        ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
        ∃ i ∈ U, ∃ j ∉ U, h s i j < 0
      (∀ i, ∀ x : Fin n → ℚ, x i = 0 → 0 ≤ q x) →
      ∀ r : Fin n,
      (∀ s : Fin n → Bool, s r = false → conn s →
        ∃ w : Fin n → ℚ, (∀ i, 0 < w i) ∧ ∀ i,
          (∑ j ∈ Finset.univ.erase i, max (-h s i j) 0 * w j) ≤ H i i * w i) →
      ∀ x, 0 ≤ q x) := by
  classical
  intro n H hH q h conn hface r cover x
  by_contra! he
  let a := fun i => decide (x i < 0)
  let s := fun i => a i ^^ a r
  have same (i j) : h s i j = h a i j := by
    dsimp only [h,s]
    cases a r <;> simp
  have ca : conn a := (Conjectures.Goldbach.Hpx24mSignCut n H hH hface x he).1
  have cs : conn s := by
    intro U hu hne
    obtain ⟨i,hi,j,hj,hh⟩ := ca U hu hne
    exact ⟨i,hi,j,hj,by rw [same]; exact hh⟩
  obtain ⟨w,hw,hb⟩ := cover s (by simp [s]) cs
  have symm (i j) : h s i j = h s j i := by
    dsimp only [h]
    rw [hH i j]
    cases s i <;> cases s j <;> rfl
  have hd (i) : h s i i = H i i := by simp [h]
  have u := HpxBudget.nonneg (h s) symm w (fun i => |x i|) hw
    (fun i => abs_nonneg _) (fun i => by rw [hd]; exact hb i)
  apply he.not_ge
  refine u.trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [same]
  dsimp only [h,a]
  by_cases hi : x i < 0 <;> by_cases hj : x j < 0 <;>
    simp [hi,hj,abs_of_neg,abs_of_nonneg,le_of_not_gt]
