import RimProbeCoastTwo

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

lemma landing.smaller (z : CriticalNet R S) (m : a ∈ U)
    (d : ∀ j ∈ U, ¬ R a j) :
    friends R S a ∪ landing R S (U.erase a) ⊆ landing R S U ∧
    friends R S a ∩ landing R S (U.erase a) ⊆ sharedLand R S U := by
  have l : friends R S a ⊆ landing R S U := by
    intro v w
    obtain ⟨s,e⟩ := friend_mem.mp w
    exact landing.mem.mpr ⟨s,fun t => d v t e,a,m,z.simple.back _ _ e⟩
  constructor
  · apply Finset.union_subset l
    intro v e
    obtain ⟨h,j,i,t,q⟩ := landing.mem.mp e
    have n : v ≠ a := by
      rintro rfl
      exact d i (Finset.mem_erase.mp t).2 q
    exact landing.mem.mpr
      ⟨h,fun p => j (Finset.mem_erase.mpr ⟨n,p⟩),i,(Finset.mem_erase.mp t).2,q⟩
  intro v x
  obtain ⟨r,s⟩ := Finset.mem_inter.mp x
  obtain ⟨_,_,i,t,q⟩ := landing.mem.mp s
  obtain ⟨n,h⟩ := Finset.mem_erase.mp t
  exact sharedLand.two (l r) h m n q (z.simple.back _ _ (friend_mem.mp r).2)

theorem landing.isolate [Fintype V] (z : MaximalNet R S)
    (s : U ⊆ S) (w : (S \ (U ∪ landing R S U)).Nonempty) (l : 2 ≤ U.card)
    (m : a ∈ U) (d : ∀ j ∈ U, ¬ R a j) :
    10 ≤ leavingEdges R S U := by
  obtain ⟨g,j⟩ := landing.smaller z.toCriticalNet m d
  have p : (U.erase a).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_erase_add_one m
    omega
  have h : (S \ (U.erase a ∪ landing R S (U.erase a))).Nonempty := by
    refine w.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) ?_)
    exact Finset.union_subset_union (Finset.erase_subset _ _)
      (Finset.Subset.trans (Finset.subset_union_right) g)
  have u := landing.five z (Finset.Subset.trans (Finset.erase_subset _ _) s) p h
  have b := at_least_five z.toCriticalNet (s m)
  have e := Nat.add_le_add (Finset.card_le_card g) (Finset.card_le_card j)
  rw [Finset.card_union_add_card_inter] at e
  exact le_trans (by omega) (e.trans (sharedLand.cost R S U))
end Frontier

end Xinghan.Plane
