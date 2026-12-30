import RimProbeDuoHigh

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

lemma extraSlots.sum_card (U : Fin 5 → Finset V) :
    (∑ i, if 2 ≤ (U i).card then (1:ℕ) else 0) = (extraSlots U).card := by
  simp [extraSlots, Finset.sum_boole]

theorem StarTransfer.people (m : StarTransfer R S a U W) :
    5 + (extraSlots U).card + (friends R S a).card ≤ ∑ i, ((U i).card + (W i).card) := by
  have c (i : Fin 5) (_ : i ∈ Finset.univ) :
      1 + (if 2 ≤ (U i).card then 1 else 0) ≤ (U i).card := by
    have e := Finset.card_pos.mpr (show (U i).Nonempty from ⟨_,m.root i⟩)
    split <;> omega
  have w := Finset.sum_le_sum c
  rw [Finset.sum_add_distrib,extraSlots.sum_card] at w
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (by simpa using w) m.sites

theorem StarTransfer.weight (m : StarTransfer R S a U W) (z : CriticalNet R S) :
    5 * ((friends R S a).card - (2:ℤ)) + 3 * (extraSlots U).card ≤
      ∑ i, branchLoad R S (U i) := by
  have c (i : Fin 5) (_ : i ∈ Finset.univ) :
      (friends R S a).card - (2:ℤ) + 3*(if 2 ≤ (U i).card then (1:ℤ) else 0) ≤
      branchLoad R S (U i) := by
    rcases branchLoad.at_one z (m.first i) (m.root i) with ⟨t,l⟩|⟨t,l⟩
    · rw [t,l,Finset.card_singleton]
      simp
    rw [ite_eq_left l]
    omega
  have w := Finset.sum_le_sum c
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole] at w
  simpa only [extraSlots,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] using w

theorem StarTransfer.minimum [Fintype V] (m : StarTransfer R S a U W) (z : MaximalNet R S) :
    12 ≤ ∑ i, ((U i).card + (W i).card) ∧
    21 ≤ ∑ i, branchLoad R S (U i) := by
  have l := m.people
  have d := m.weight z.toCriticalNet
  have c := at_least_five z.toCriticalNet (m.first 0 (m.root 0))
  by_cases r : (friends R S a).card = 5
  · have e := m.five z r
    omega
  by_cases t : (friends R S a).card = 6
  · have e := m.six z.toCriticalNet t
    omega
  omega
end Frontier

end Xinghan.Plane
