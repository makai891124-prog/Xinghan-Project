import RingData

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {N : Finset V} {a : V}

def farFrom (R : V → V → Prop) (N : Finset V) (a : V) : Finset V :=
  (N.erase a) \ friends R N a

lemma far_from_iff {i : V} : i ∈ farFrom R N a ↔ i ∈ N ∧ i ≠ a ∧ ¬ R a i := by
  rw [farFrom,Finset.mem_sdiff,Finset.mem_erase,friend_mem]
  tauto

lemma split_ring (h : RingData R N) (ha : a ∈ N) :
    (friends R N a).card = 2 ∧ (farFrom R N a).card = 2 := by
  have near : ApartWithin R (friends R N a) := by
    intro i hi j hj
    obtain ⟨ni,ri⟩ := friend_mem.mp hi
    obtain ⟨nj,rj⟩ := friend_mem.mp hj
    exact ring_triangle h ha ni nj ri rj
  have far : CompleteWithin R (farFrom R N a) := by
    intro i hi j hj d
    obtain ⟨ni,ei,ri⟩ := far_from_iff.mp hi
    obtain ⟨nj,ej,rj⟩ := far_from_iff.mp hj
    exact ring_third h ha ni nj ei.symm ej.symm d ri rj
  have left : (friends R N a).card ≤ 2 := h.void _ (Finset.filter_subset _ N) near
  have right := h.full _ (fun _ e => (far_from_iff.mp e).1) far
  have sub : friends R N a ⊆ N.erase a := by
    intro i hi
    obtain ⟨ni,ri⟩ := friend_mem.mp hi
    exact Finset.mem_erase.mpr ⟨(h.simple.diff _ _ ri).symm,ni⟩
  have size : (farFrom R N a).card = (N.erase a).card - (friends R N a).card :=
    Finset.card_sdiff_of_subset sub
  have bound := Finset.card_erase_add_one ha
  rw [h.size] at bound
  omega

lemma toward_pair (h : RingData R N) (ha : a ∈ N) {d : V} (hd : d ∈ farFrom R N a) :
    ∃ b ∈ friends R N a, R b d := by
  obtain ⟨dn,da,na⟩ := far_from_iff.mp hd
  obtain ⟨b,c,ne,p⟩ := Finset.card_eq_two.mp (split_ring h ha).1
  have hb : b ∈ friends R N a := by rw [p];simp
  have hc : c ∈ friends R N a := by rw [p];simp
  obtain ⟨bn,ab⟩ := friend_mem.mp hb
  obtain ⟨cn,ac⟩ := friend_mem.mp hc
  by_cases bd : R b d
  · exact ⟨b,hb,bd⟩
  by_cases cd : R c d
  · exact ⟨c,hc,cd⟩
  have nb : d ≠ b := fun e => na (e.symm ▸ ab)
  have nc : d ≠ c := fun e => na (e.symm ▸ ac)
  have r := ring_third h dn bn cn nb nc ne
    (fun t => bd (h.simple.back _ _ t)) (fun t => cd (h.simple.back _ _ t))
  exact False.elim (ring_triangle h ha bn cn ab ac r)

def Rim (R : V → V → Prop) (N : Finset V) (a b c d e : V) : Prop :=
  N = {a,b,c,d,e} ∧ R a b ∧ R b c ∧ R c d ∧ R d e ∧ R e a ∧
    ¬R a c ∧ ¬R b d ∧ ¬R c e ∧ ¬R d a ∧ ¬R e b

theorem rim_order (h : RingData R N) (ha : a ∈ N) :
    ∃ b c d e, Rim R N a b c d e := by
  obtain ⟨c,d,ne,p⟩ := Finset.card_eq_two.mp (split_ring h ha).2
  have hc : c ∈ farFrom R N a := by rw [p];simp
  have hd : d ∈ farFrom R N a := by rw [p];simp
  obtain ⟨cn,ca,ac⟩ := far_from_iff.mp hc
  obtain ⟨dn,da,ad⟩ := far_from_iff.mp hd
  have cd := ring_third h ha cn dn ca.symm da.symm ne ac ad
  obtain ⟨b,hb,bc⟩ := toward_pair h ha hc
  obtain ⟨e,he,ed⟩ := toward_pair h ha hd
  obtain ⟨bn,ab⟩ := friend_mem.mp hb
  obtain ⟨en,ae⟩ := friend_mem.mp he
  have eb : e ≠ b := fun t => ring_triangle h bn cn dn bc (t ▸ ed) cd
  have near : friends R N a = {e,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset he
      (Finset.singleton_subset_iff.mpr hb))
    rw [Finset.card_pair eb,(split_ring h ha).1]
  refine ⟨b,c,d,e,?_,ab,bc,cd,h.simple.back _ _ ed,h.simple.back _ _ ae,
    ac,?_,?_,(fun t => ad (h.simple.back _ _ t)),ring_triangle h ha en bn ae ab⟩
  · apply Finset.Subset.antisymm
    · intro i hi
      by_cases eq : i = a
      · exact Finset.mem_insert.mpr (Or.inl eq)
      by_cases r : R a i
      · have t : i ∈ friends R N a := friend_mem.mpr ⟨hi,r⟩
        rw [near] at t
        simp only [Finset.mem_insert,Finset.mem_singleton] at t ⊢
        tauto
      · have t : i ∈ farFrom R N a := far_from_iff.mpr ⟨hi,eq,r⟩
        rw [p] at t
        simp only [Finset.mem_insert,Finset.mem_singleton] at t ⊢
        tauto
    · exact Finset.insert_subset ha (Finset.insert_subset bn (Finset.insert_subset cn
        (Finset.insert_subset dn (Finset.singleton_subset_iff.mpr en))))
  · exact fun t => ring_triangle h bn cn dn bc t cd
  · exact fun t => ring_triangle h en cn dn (h.simple.back _ _ t) ed cd

end Xinghan.Plane
