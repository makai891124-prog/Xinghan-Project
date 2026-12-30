import RimProbeDuoTransfer

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c v : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

theorem StarTransfer.sites (m : StarTransfer R S a U W) :
    (friends R S a).card ≤ ∑ i, (W i).card := by
  have t : friends R S a ⊆ Finset.univ.biUnion W := by
    intro v e
    obtain ⟨i,r⟩ := m.touches _ (friend_mem.mp e).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,r⟩
  exact (Finset.card_le_card t).trans Finset.card_biUnion_le

theorem StarTransfer.low (m : StarTransfer R S a U W) (z : CriticalNet R S)
    (r : (friends R S a).card ≤ 6) (j : (U i).card ≤ 1) (b : v ∈ W i) :
    W i = {v} ∧ (friends R S v).card = (friends R S a).card := by
  have w := m.equal i
  have t : U i = {a} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (m.root i))
      (by simpa using j)
  rw [t] at w
  have l := branchLoad.at_one z (m.last i) b
  have y := at_least_five z (m.last _ b)
  have u : branchLoad R S (W i) = (friends R S a).card - (2:ℤ) := by
    rw [←w];simp [branchLoad]
  rcases l with ⟨l,h⟩|l
  · exact ⟨h,by omega⟩
  omega

variable [Fintype V]

theorem FullFan.two_higher (h : FullFan R x p) (z : MaximalNet R S) :
    ∃ i j, i ≠ j ∧ 5 < (friends R S (p i)).card ∧ 5 < (friends R S (p j)).card := by
  have l (i : Fin 5) : ∃ k, k ≠ i ∧ 5 < (friends R S (p k)).card := by
    by_contra! w
    have u (s : Fin 5) (e : s ≠ i) : (friends R S (p s)).card = 5 :=
      le_antisymm (w _ e) (at_least_five z.toCriticalNet (z.names _ _ (h.spoke _)).2)
    exact h.no_triple_five z (i+1) (u _ ((by decide : ∀ j : Fin 5, j+1 ≠ j) i))
      (u _ ((by decide : ∀ j : Fin 5, j+1+1 ≠ j) i))
      (u _ ((by decide : ∀ j : Fin 5, j+1+2 ≠ j) i))
  obtain ⟨i,_,a⟩ := l 0
  obtain ⟨j,e,b⟩ := l i
  exact ⟨_,_,e.symm,a,b⟩
end Frontier

end Xinghan.Plane
