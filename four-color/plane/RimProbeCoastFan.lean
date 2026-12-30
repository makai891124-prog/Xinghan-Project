import RimProbeCoastEight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

variable [Fintype V]

theorem FullFan.eight_out (h : FullFan R x p) (z : MaximalNet R S)
    (s : U ⊆ S.erase x) (l : 2 ≤ U.card) (e : ∀ i, p i ∉ U)
    (r : a ∈ S) (u : a ∉ U) (m : a ≠ x) (d : ¬R x a) : 8 ≤ leavingEdges R S U := by
  have f : U ⊆ S := s.trans (Finset.erase_subset _ _)
  have x₀ := (z.names _ _ (h.spoke 0)).1
  have j (i : V) (g : R x i) : i ∉ U := by
    obtain ⟨k,rfl⟩ := h.full _ g
    exact e k
  have x₁ : x ∉ U := fun w => (Finset.mem_erase.mp (s w)).1 rfl
  have w := landing.stays (R:=R) x₀ x₁ j
  apply landing.eight z f ⟨x,w⟩ l
  by_contra! k
  have b := z.internal_six (fun _ t => (landing.mem.mp t).1)
    (show (landing R S U).card ≤ 5 by omega) (landing.first f)
    (Finset.card_pos.mp (by omega)) ⟨x,w⟩ (landing.guards z.toCriticalNet U)
  have t : (S \ (U ∪ landing R S U)).card ≤ 1 := by omega
  have p (i : V) (i₀ : i ∈ S) (i₁ : i ∉ U) (i₂ : i ≠ x) : i ∈ landing R S U := by
    by_contra n
    exact i₂ (Finset.card_le_one.mp t i (Finset.mem_sdiff.mpr
      ⟨i₀,mt Finset.mem_union.mp (not_or.mpr ⟨i₁,n⟩)⟩) _ w)
  have q : friends R S x ⊆ landing R S U := by
    intro i g
    obtain ⟨t,b⟩ := friend_mem.mp g
    exact p i t (j _ b) (z.simple.diff _ _ b).symm
  have c := Finset.eq_of_subset_of_card_le q ((Nat.le_of_lt_succ k).trans
    (at_least_five z.toCriticalNet x₀))
  exact d (friend_mem.mp (c.symm ▸ p a r u m)).2
end Frontier

end Xinghan.Plane
