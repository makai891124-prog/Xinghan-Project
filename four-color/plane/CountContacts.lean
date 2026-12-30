import ThirdContact

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

theorem contact_bound (z : CriticalNet R S) (e : R x i) :
    (friends R (friends R S x) i).card ≤ 2 := by
  by_contra bad
  obtain ⟨a,ma,b,mb,t,mt,ab,p,q⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_ge bad)
  obtain ⟨ha,ia⟩ := friend_mem.mp ma
  obtain ⟨hb,ib⟩ := friend_mem.mp mb
  obtain ⟨ht,it⟩ := friend_mem.mp mt
  exact no_third_contact (around_critical z e) e (friend_mem.mp ha).2 ia
    (friend_mem.mp hb).2 ib (friend_mem.mp ht).2 it ab p q

lemma across_count (h : Neighbours R) (U W : Finset V) :
    (∑ i ∈ U, (friends R W i).card) = ∑ i ∈ W, (friends R U i).card := by
  simp only [friends,Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    if_congr ⟨h.back _ _,h.back _ _⟩ rfl rfl

lemma friends_subset (R : V → V → Prop) (s : U ⊆ W) (x : V) :
    friends R U x ⊆ friends R W x := by
  intro j hj
  obtain ⟨q,t⟩ := friend_mem.mp hj
  exact friend_mem.mpr ⟨s q,t⟩

lemma swap_common (R : V → V → Prop) (S : Finset V) (x i : V) :
    friends R (friends R S x) i = friends R (friends R S i) x := by
  ext j
  simp only [friend_mem]
  exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩

end Xinghan.Plane
