import RimProbePentShort

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {A : Fin 5 → ℤ} {m k c : ℤ} {i j : Fin 5}


def emptyMin (m t : ℤ) := max 0 (m-t)
def wheelMin (m t : ℤ) := max 0 (t-2*m)

/-- An empty slot has size one and no A-mark. A wheel has size
    two and one A-mark in each position. The remaining slots are short. -/
def PentDeck (m : ℤ) (A : Fin 5 → ℤ) (e w : ℤ) : Prop :=
  0 ≤ e ∧ 0 ≤ w ∧ ShortDeck (m-e-2*w) (fun j => A j - w)

theorem PentBudget.pack (h : PentBudget m A) :
    PentDeck m A (emptyMin m (∑ i, A i)) (wheelMin m (∑ i, A i)) := by
  let t := ∑ i, A i
  let e := emptyMin m t
  let w := wheelMin m t
  have c : 2*t ≤ 5*m := h.sum_cap
  have d := h.nonneg
  have pos : 0 ≤ t := Finset.sum_nonneg (fun j _ => h.left j)
  have u : 0 ≤ e ∧ 0 ≤ w := by unfold e w emptyMin wheelMin; omega
  have b : PentBudget (m-e-2*w) (fun j => A j - w) := by
    constructor
    · intro i
      have g : t-2*m ≤ A i := h.floor _
      have f := h.left i
      unfold w wheelMin
      omega
    intro i
    have k : A i + A (i+2) ≤ t := by
      unfold t
      rw [pent_five_sum _ i]
      have s := h.left (i+1)
      have z := h.left (i+3)
      have y := h.left (i+4)
      omega
    have l := h.right i
    unfold e emptyMin
    omega
  refine ⟨u.1,u.2,b.short ?_ ?_⟩ <;>
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] <;>
    unfold e w emptyMin wheelMin <;> unfold t at * <;> omega

end Frontier

end Xinghan.Plane
