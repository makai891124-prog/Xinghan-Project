import Star

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S N K : Finset V} {a b c : V}

structure RingData (R : V → V → Prop) (N : Finset V) : Prop where
  simple : Neighbours R
  size : N.card = 5
  full : ∀ K ⊆ N, CompleteWithin R K → K.card ≤ 2
  void : ∀ K ⊆ N, ApartWithin R K → K.card ≤ 2

theorem local_ring (z : CriticalNet R S) {x : V} (hx : x ∈ degreeFive R S) :
    RingData R (friends R S x) := by
  obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
  refine ⟨z.simple,e,?_,?_⟩
  · intro K sub hc
    by_contra bad
    obtain ⟨U,s,t⟩ := Finset.exists_subset_card_eq (show 3 ≤ K.card by omega)
    apply no_fan_triangle z h (s.trans sub) t
    exact fun _ a _ b => hc _ (s a) _ (s b)
  · intro K sub hc
    by_contra bad
    have q := star_capacity z h sub (Finset.card_pos.mp (by omega)) hc
    omega

lemma full_add (h : Neighbours R) (hc : CompleteWithin R K)
    (e : ∀ i ∈ K, R a i) : CompleteWithin R (insert a K) := by
  intro i hi j hj ne
  rcases Finset.mem_insert.mp hi with rfl|ni <;>
    rcases Finset.mem_insert.mp hj with rfl|nj
  · exact False.elim (ne rfl)
  · exact e _ nj
  · exact h.back _ _ (e _ ni)
  · exact hc _ ni _ nj ne

lemma void_add (h : Neighbours R) (hc : ApartWithin R K)
    (e : ∀ i ∈ K, ¬ R a i) : ApartWithin R (insert a K) := by
  intro i hi j hj hit
  rcases Finset.mem_insert.mp hi with rfl|ni <;>
    rcases Finset.mem_insert.mp hj with rfl|nj
  · exact h.diff _ _ hit rfl
  · exact e _ nj hit
  · exact e _ ni (h.back _ _ hit)
  · exact hc _ ni _ nj hit

lemma ring_triangle (r : RingData R N) (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (ab : R a b) (ac : R a c) : ¬R b c := by
  intro bc
  have full : CompleteWithin R {a,b,c} := by
    apply full_add r.simple
    · apply full_add r.simple
      · intro i hi j hj ne
        exact False.elim (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))
      · simpa only [Finset.mem_singleton,forall_eq] using bc
    · simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro ab ac
  have sz := r.full _ (Finset.insert_subset ha (Finset.insert_subset hb
    (Finset.singleton_subset_iff.mpr hc))) full
  have e : ({a,b,c} : Finset V).card = 3 := Finset.card_eq_three.mpr
    ⟨a,b,c,r.simple.diff _ _ ab,r.simple.diff _ _ ac,r.simple.diff _ _ bc,rfl⟩
  omega

lemma ring_third (r : RingData R N) (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (ab : ¬ R a b) (ac : ¬ R a c) :
    R b c := by
  by_contra bc
  have free : ApartWithin R {a,b,c} := by
    apply void_add r.simple
    · apply void_add r.simple
      · intro i hi j hj e
        exact r.simple.diff _ _ e ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)
      · simpa only [Finset.mem_singleton,forall_eq] using bc
    · simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro ab ac
  have sz := r.void _ (Finset.insert_subset ha (Finset.insert_subset hb
    (Finset.singleton_subset_iff.mpr hc))) free
  have e : ({a,b,c} : Finset V).card = 3 := Finset.card_eq_three.mpr
    ⟨a,b,c,nab,nac,nbc,rfl⟩
  omega

end Xinghan.Plane
