import RimProbePentPeel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}


def pointFive (i j : Fin 5) : ℤ := if i = j then 1 else 0
def domino (i j : Fin 5) : ℤ := pointFive i j + pointFive (i+1) j

lemma point_sum (i : Fin 5) : (∑ j, pointFive i j) = 1 := Fintype.sum_ite_eq i (fun _ => (1:ℤ))

lemma domino_sum (i : Fin 5) : (∑ j, domino i j) = 2 := by
  unfold domino
  rw [Finset.sum_add_distrib,point_sum,point_sum]
  rfl

lemma domino_cut (i j : Fin 5) :
    domino i j + domino i (j+2) = (if j = i+2 then 0 else 1) := by
  revert i j
  decide

theorem PentBudget.cut (h : PentBudget m A) (b : 0 < A i) (c : 0 < A (i+1))
    (d : A (i+2) + A (i+4) < m) :
    PentBudget (m-1) (fun j => A j - domino i j) := by
  constructor
  · intro j
    have t := h.left j
    have e : i ≠ i+1 := (by decide : ∀ s : Fin 5, s ≠ s+1) i
    unfold domino pointFive
    by_cases w : i = j
    · subst j; rw [ite_eq_left rfl,ite_eq_right e.symm]; omega
    rw [ite_eq_right w]
    split
    · rename_i q;rw [← q];omega
    omega
  intro j
  have t := h.right j
  have g := domino_cut i j
  by_cases w : j = i+2
  · rw [ite_eq_left w] at g
    subst j
    rw [add_assoc i 2 2,show (2:Fin 5)+2 = 4 from rfl] at g ⊢
    omega
  rw [ite_eq_right w] at g
  omega

end Frontier

end Xinghan.Plane
