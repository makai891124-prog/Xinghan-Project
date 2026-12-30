import RimProbePentBudget

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}


/-- When an adjacent pair cannot be subtracted, one new position must
    also be positive. If no pair can be peeled the equality travels
    around the ring and forces the uniform, overfull case. -/
theorem PentBudget.pick (h : PentBudget m A) (a : m < ∑ i, A i)
    (b : ∑ i, A i ≤ 2*m) :
    ∃ i, 0 < A i ∧ 0 < A (i+1) ∧ A (i+2) + A (i+4) < m := by
  by_contra fail
  let hit (i : Fin 5) := 0 < A i ∧ 0 < A (i+1)
  have tight (s : Fin 5) (u : hit s) : A (s+2) + A (s+4) = m := by
    apply le_antisymm
    · simpa only [add_assoc,show (2:Fin 5)+2 = 4 from rfl] using h.right (s+2)
    exact le_of_not_gt fun k => fail ⟨s,u.1,u.2,k⟩
  have step (s : Fin 5) (u : hit s) : hit (nxt s) := by
    have t := tight s u
    have z := h.right (s+4)
    rw [(by decide : ∀ w : Fin 5, w+4+2 = w+1) s] at z
    refine ⟨u.2,?_⟩
    rw [nxt,add_assoc,show (1:Fin 5)+1 = 2 from rfl]
    have w := u.2
    omega
  obtain ⟨i,d⟩ := h.adjacent a
  have all (j : Fin 5) : hit j := by
    rcases around_five i j with rfl|rfl|rfl|rfl|rfl
    · exact d
    · exact step _ d
    · exact step _ (step _ d)
    · exact step _ (step _ (step _ d))
    exact step _ (step _ (step _ (step _ d)))
  have t : (∑ j : Fin 5, (A (j+2) + A (j+4))) = ∑ _j : Fin 5, m :=
    Finset.sum_congr rfl (fun j _ => tight j (all _))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib,shift_five_mass A 2,shift_five_mass A 4] at t
  omega

end Frontier

end Xinghan.Plane
