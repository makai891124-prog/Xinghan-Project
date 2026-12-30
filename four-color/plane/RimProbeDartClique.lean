import RimProbeMassForty

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

lemma three_closed (z : CriticalNet R S)
    (u : U.card = 3) (m : ∀ b ∈ U, R a b)
    (p : ∀ b ∈ U, ∀ c ∈ U, b ≠ c → R b c)
    (v : b ∈ U) (f : R a c) (g : R b c) : c ∈ U := by
  have w : U.erase b ⊆ friends R (friends R S a) b := by
    intro j e
    obtain ⟨d,r⟩ := Finset.mem_erase.mp e
    exact friend_mem.mpr ⟨friend_mem.mpr ⟨(z.names _ _ (m j r)).2,m j r⟩,p _ v _ r d.symm⟩
  have l := contact_bound z (m b v)
  have y := Finset.card_erase_add_one v
  have e := Finset.eq_of_subset_of_card_le w (by omega)
  exact Finset.mem_of_mem_erase (e.symm ▸ friend_mem.mpr ⟨friend_mem.mpr ⟨(z.names _ _ f).2,f⟩,g⟩)

theorem MaximalNet.no_three_friends (z : MaximalNet R S)
    (u : U.card = 3) (m : ∀ b ∈ U, R a b)
    (p : ∀ b ∈ U, ∀ c ∈ U, b ≠ c → R b c) : False := by
  obtain ⟨D,ft,G,k,h,o⟩ := cheapest z.drawn
  obtain ⟨b,v⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨i,rfl,rfl⟩ := h.edge _ _ (m b v)
  have ring {j : D} (e : G.cface i j) : k (G.edge j) ∈ U := by
    induction e with
    | refl => exact v
    | @tail l j way t ih =>
      rw [←t]
      have d := all_live z.simple h o (G.face l)
      rw [drawing_face h,← (h.region _ _).mpr way] at d
      exact three_closed z.toCriticalNet u m p ih d (z.consecutive h o l)
  have e : friends R S (k i) ⊆ U := by
    intro j v
    obtain ⟨r,p,d⟩ := h.edge _ _ (friend_mem.mp v).2
    rw [←d]
    exact ring ((h.region _ _).mp p.symm)
  have r := Finset.card_le_card e
  have l := at_least_five z.toCriticalNet (label_in_set z.simple h o z.names i)
  omega

end Frontier

end Xinghan.Plane
