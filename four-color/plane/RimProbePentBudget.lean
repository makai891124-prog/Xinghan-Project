import RimProbePentGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}

/-- Here m is the common level. These are exactly the ten
    nonnegativity conditions after the four independent linear equations. -/
structure PentBudget (m : ℤ) (A : Fin 5 → ℤ) : Prop where
  left : ∀ i, 0 ≤ A i
  right : ∀ i, A i + A (i+2) ≤ m

lemma PentBudget.nonneg (h : PentBudget m A) : 0 ≤ m := by
  exact le_trans (add_nonneg (h.left 0) (h.left _)) (h.right _)

lemma PentBudget.dominates (h : PentBudget m A) (i : Fin 5) : A i ≤ m :=
  le_trans (le_add_of_nonneg_right (h.left _)) (h.right _)

theorem PentBudget.sum_cap (h : PentBudget m A) : 2 * (∑ i, A i) ≤ 5*m := by
  have t : ∑ i, (A i + A (i+2)) ≤ ∑ _i : Fin 5, m :=
    Finset.sum_le_sum (fun i _ => h.right i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib,shift_five_mass A 2] at t
  omega

theorem PentBudget.floor (h : PentBudget m A) (i : Fin 5) :
    (∑ j, A j) - 2*m ≤ A i := by
  have t := h.right (i+1)
  have u := h.right (i+2)
  rw [add_assoc,show (1:Fin 5)+2 = 3 from rfl] at t
  rw [add_assoc,show (2:Fin 5)+2 = 4 from rfl] at u
  rw [pent_five_sum _ i]
  omega

lemma PentBudget.adjacent (h : PentBudget m A) (a : m < ∑ i, A i) :
    ∃ i, 0 < A i ∧ 0 < A (i+1) := by
  have f : ∃ i, 0 < A i := by
    by_contra g
    have q : (∑ i, A i) ≤ 0 := Finset.sum_nonpos fun i _ =>
      le_of_not_gt (fun p => g ⟨i,p⟩)
    have b := h.nonneg
    omega
  obtain ⟨i,r⟩ := f
  by_contra g
  have d : A (i+1) ≤ 0 := le_of_not_gt (fun t => g ⟨i,r,t⟩)
  have e : A (i+4) ≤ 0 := by
    apply le_of_not_gt
    exact fun b => g ⟨i+4,b,by rwa [show i+4+1 = i from (by decide : ∀ s : Fin 5, s+4+1 = s) i]⟩
  have v := h.right (i+3)
  rw [show i+3+2 = i from (by decide : ∀ s : Fin 5, s+3+2 = s) i] at v
  have w := h.right i
  rw [pent_five_sum _ i] at a
  have c : 0 < A (i+2) := by omega
  have q : 0 < A (i+3) := by omega
  exact g ⟨i+2,c,by rwa [show i+2+1 = i+3 from add_assoc _ _ _]⟩

end Frontier

end Xinghan.Plane
