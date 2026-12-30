import TrailSets

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}

def SplitTrail (R : V → V → Prop) (a b : V) (S : Finset V) (P : V → Prop) :=
  ∃ (L M : Finset V) (u v : V), L ⊆ S ∧ M ⊆ S ∧ (∀ i ∈ L, i ∉ M) ∧
    TrailSet R a u L ∧ TrailSet R v b M ∧ R u v ∧ (∃ i ∈ L, P i) ∧ (∃ j ∈ M, P j)

lemma split_last (p : TrailSet R a b L) (e : R b c) (n : c ∉ L)
    (hi : ∃ i ∈ L, P i) (hc : P c) : SplitTrail R a c (insert c L) P := by
  refine ⟨L,{c},b,c,Finset.subset_insert _ _,Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self _ _),?_,p,.point,e,hi,c,Finset.mem_singleton_self _,hc⟩
  exact fun _ h t => n (Finset.mem_singleton.mp t ▸ h)

theorem split_trail (p : TrailSet R a b L) (hi : ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ P i ∧ P j) :
    SplitTrail R a b L P := by
  induction p with
  | point =>
    obtain ⟨i,hi,j,hj,d,_⟩ := hi
    exact False.elim (d ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm))
  | @add b c L p e n h =>
    obtain ⟨i,hi,j,hj,d,u,v⟩ := hi
    rcases Finset.mem_insert.mp hi with rfl|m
    · exact split_last p e n ⟨j,(Finset.mem_insert.mp hj).resolve_left (Ne.symm d),v⟩ u
    rcases Finset.mem_insert.mp hj with rfl|r
    · exact split_last p e n ⟨i,m,u⟩ v
    obtain ⟨A,B,r,s,asub,bsub,apart,ga,gb,w,one,z,hz,pz⟩ := h ⟨i,m,j,r,d,u,v⟩
    refine ⟨A,insert c B,r,s,asub.trans (Finset.subset_insert _ _),
      Finset.insert_subset_insert _ bsub,?_,ga,.add gb e (mt (@bsub c) n),w,one,
      z,Finset.mem_insert_of_mem hz,pz⟩
    intro k hk q
    rcases Finset.mem_insert.mp q with rfl|t
    · exact n (asub hk)
    · exact apart _ hk t

lemma trail_lift {T : V → V → Prop} (p : TrailSet R a b L)
    (h : ∀ i ∈ L, ∀ j ∈ L, R i j → T i j) : TrailSet T a b L := by
  induction p with
  | point => exact .point
  | add p e n ih =>
    exact .add (ih (fun _ a _ b => h _ (Finset.mem_insert_of_mem a) _
      (Finset.mem_insert_of_mem b))) (h _ (Finset.mem_insert_of_mem (trail_ends p).2)
      _ (Finset.mem_insert_self _ _) e) n

end Xinghan.Plane
