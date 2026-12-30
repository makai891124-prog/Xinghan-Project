import RimProbeCoastBase

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

lemma sharedLand.sub : sharedLand R S U ⊆ landing R S U := Finset.filter_subset _ _

lemma sharedLand.two (d : v ∈ landing R S U)
    (t : a ∈ U) (j : b ∈ U) (n : a ≠ b) (e : R v a) (r : R v b) :
    v ∈ sharedLand R S U :=
  Finset.mem_filter.mpr ⟨d,Finset.one_lt_card.mpr
    ⟨a,friend_mem.mpr ⟨t,e⟩,b,friend_mem.mpr ⟨j,r⟩,n⟩⟩

lemma sharedLand.cost (R : V → V → Prop) (S U : Finset V) :
    (landing R S U).card + (sharedLand R S U).card ≤ leavingEdges R S U := by
  have a (v : V) (w : v ∈ landing R S U) :
      1 + (if 2 ≤ (friends R U v).card then 1 else 0) ≤ (friends R U v).card := by
    have d := Finset.card_pos.mpr (Finset.mem_filter.mp w).2
    split <;> omega
  have b := Finset.sum_le_sum a
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,
    smul_eq_mul,mul_one,Nat.cast_id,leavingEdges,sharedLand] using b

lemma sharedLand.split (z : CriticalNet R S) (U : Finset V) (a : V) :
    fence R (U.erase a) (insert a (landing R S (U.erase a))) := by
  intro v m w n r
  exact Finset.mem_insert_of_mem (landing.guards z _ v m w n r)

lemma sharedLand.not_hit (z : CriticalNet R S) (t : a ∈ U)
    (r : w ∈ landing R S U) (n : w ∉ sharedLand R S U) (e : R a w) :
    w ∉ insert a (landing R S (U.erase a)) := by
  intro d
  rcases Finset.mem_insert.mp d with l|k
  · exact z.simple.diff _ _ e l.symm
  obtain ⟨_,_,b,m,h⟩ := landing.mem.mp k
  obtain ⟨j,p⟩ := Finset.mem_erase.mp m
  exact n (sharedLand.two r p t j h (z.simple.back _ _ e))
end Frontier

end Xinghan.Plane
