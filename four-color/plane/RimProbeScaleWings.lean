import RimProbeScaleRange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable {M : V → Fin 5 → Prop} {u : Fin 6 → V}

theorem StarTransfer.tight_neighbour [Fintype V] (t : StarTransfer R S a U W) (z : MaximalNet R S)
    (r : (friends R S a).card = 5) (w : stepMass U W ≤ 12)
    (e : R a b) (v : 5 < (friends R S b).card) : 8 ≤ (friends R S b).card := by
  obtain ⟨i,j⟩ := t.touches _ e
  have y := t.min_pair
  have f := t.five z r
  unfold stepMass at w
  have p : (W i).card ≤ 1 := by
    by_contra! m
    have h := Finset.card_pos.mpr (show (extraSlots W).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩)
    omega
  have k : W i = {b} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr j)
    (by simpa using p)).symm
  have u := t.equal i
  rw [k,show branchLoad R S {b} = (friends R S b).card - (2:ℤ) by simp [branchLoad]] at u
  rcases branchLoad.at_one z.toCriticalNet (t.first i) (t.root i) with l|l <;> omega

theorem StarTransfer.tight_two [Fintype V] (t : StarTransfer R S a U W) (z : MaximalNet R S)
    (r : (friends R S a).card = 5) (w : stepMass U W ≤ 12) :
    ∃ b c, R a b ∧ R a c ∧ b ≠ c ∧
      8 ≤ (friends R S b).card ∧ 8 ≤ (friends R S c).card := by
  obtain ⟨p,h⟩ := z.fan (t.first _ (t.root 0)) r
  obtain ⟨i,j,l,m,n⟩ := h.two_higher z
  exact ⟨_,_,h.spoke i,h.spoke j,h.inj.ne l,t.tight_neighbour z r w (h.spoke i) m,
    t.tight_neighbour z r w (h.spoke j) n⟩
end Frontier

end Xinghan.Plane
