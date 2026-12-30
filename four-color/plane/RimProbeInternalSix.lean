import RimProbeCutCycle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {a₁ b₁ c₁ d₁ e₁ : V}

def loneSide (R : V → V → Prop) (S K : Finset V) :=
  ∃ i ∈ degreeFive R S, friends R S i = K

lemma single_side (z : CriticalNet R S) (k : K.card ≤ 5) (s : U ⊆ S \ K)
    (q : fence R U K) (u : U.Nonempty) (e : U.card ≤ 1) : loneSide R S K := by
  obtain ⟨i,v⟩ := u
  have w := (Finset.mem_sdiff.mp (s v)).1
  have p : friends R S i ⊆ K := by
    intro j h
    have a := (friend_mem.mp h).2
    exact q i v j (fun t => z.simple.diff _ _ a (Finset.card_le_one.mp e i v j t)) a
  have a := at_least_five z w
  have c := Finset.card_le_card p
  exact ⟨i,Finset.mem_filter.mpr ⟨w,by omega⟩,Finset.eq_of_subset_of_card_le p (by omega)⟩

variable [Fintype V]

theorem MaximalNet.internal_six (z : MaximalNet R S) (ks : K ⊆ S)
    (k : K.card ≤ 5) (s : U ⊆ S \ K) (u : U.Nonempty) (v : (S \ (U ∪ K)).Nonempty)
    (q : fence R U K) : U.card = 1 ∨ (S \ (U ∪ K)).card = 1 := by
  obtain ⟨p,h,e⟩ := z.fence_five ks k ⟨U,s,u,v,q⟩
  have a := Finset.card_pos.mpr u
  have b := Finset.card_pos.mpr v
  by_contra fail
  obtain ⟨c,d⟩ := not_or.mp fail
  rw [←e] at s q b d
  exact z.pentagon h s q (by omega) (by omega)

theorem MaximalNet.small_cut_is_neighbourhood (z : MaximalNet R S) (ks : K ⊆ S)
    (k : K.card ≤ 5) (c : separatedBy R S K) : loneSide R S K := by
  obtain ⟨U,s,u,v,q⟩ := c
  rcases z.internal_six ks k s u v q with h|h
  · exact single_side z.toCriticalNet k s q u h.le
  exact single_side z.toCriticalNet k (opposite_part s u).1
    (complement_fence z.toCriticalNet q) v h.le

theorem MaximalNet.no_cut_at_edge (z : MaximalNet R S) (ks : K ⊆ S)
    (k : K.card ≤ 5) (a : v ∈ K) (b : w ∈ K)
    (flank : ∀ i ∈ degreeFive R S, ¬bothNear R v w i) : ¬separatedBy R S K := by
  intro c
  obtain ⟨i,m,e⟩ := z.small_cut_is_neighbourhood ks k c
  rw [← e] at a b
  exact flank i m ⟨z.simple.back _ _ (friend_mem.mp a).2,z.simple.back _ _ (friend_mem.mp b).2⟩

end Frontier

end Xinghan.Plane
