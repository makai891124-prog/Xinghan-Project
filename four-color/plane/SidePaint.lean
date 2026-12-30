import Fences

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

def sidePaint (R : V → V → Prop) (U K : Finset V) :=
  ∃ f : V → Quad, Set.InjOn f ↑K ∧ ∀ i j, i ∉ U → j ∉ U → R i j → f i ≠ f j

theorem paint_far (z : CriticalNet R S) (ks : K ⊆ S) (tight : exactFence R S K)
    (side : U ⊆ S \ K) (hu : U.Nonempty) (hv : (S \ (U ∪ K)).Nonempty)
    (h : fence R U K) (tk : t ∈ K) (all : CompleteWithin R (K.erase t)) :
    sidePaint R U K := by
  obtain ⟨x,W,hit,sw,draw,touch⟩ :=
    component_touches z.simple z.drawn z.names tight side hu hv h
  obtain ⟨xs,xk⟩ := Finset.mem_sdiff.mp (side (sw hit))
  have away (j : V) (hj : j ∈ K) : j ∉ U :=
    fun r => (Finset.mem_sdiff.mp (side r)).2 hj
  let T := quotientAdj R (gather x W)
  have ht : Neighbours T := quotient_undirected z.simple _
  have eq (j : V) (hj : j ∉ U) : gather x W j = j := away_gather _ _ (mt (@sw j) hj)
  have beyond (j : V) (hj : j ∉ U) : fuse x t j = j :=
    ite_eq_right (show j ≠ x from fun e => hj (e.symm ▸ sw hit))
  have cross (j : V) (hj : j ∈ K) : T x j := by
    obtain ⟨i,hi,e⟩ := touch _ hj
    exact ⟨fun r => xk (r.symm ▸ hj),i,j,e,here_gather _ _ hi,eq _ (away j hj)⟩
  have xt := ht.diff _ _ (cross _ tk)
  have names : CoversNames (quotientAdj T (fuse x t)) (S.erase x) := by
    have old := gather_keep x xs z.names W
    have mem (i : V) (hi : i ∈ S) : fuse x t i ∈ S.erase x := by
      by_cases v : i = x
      · rw [v,fuse_here]
        exact Finset.mem_erase.mpr ⟨xt.symm,ks tk⟩
      · rw [fuse,ite_eq_right v];exact Finset.mem_erase.mpr ⟨v,hi⟩
    rintro _ _ ⟨_,i,j,e,rfl,rfl⟩
    exact ⟨mem _ (old _ _ e).1,mem _ (old _ _ e).2⟩
  obtain ⟨f,hf⟩ := z.smaller (Finset.erase_ssubset xs) (quotient_undirected ht _)
    (collapse_edge draw (cross _ tk) xt) names
  have far (i j : V) (a : i ∉ U) (b : j ∉ U) (e : R i j) : f i ≠ f j :=
    hf _ _ (fixed_edge ht (beyond _ a) (beyond _ b) (fixed_edge z.simple (eq _ a) (eq _ b) e))
  have link (i : V) (hi : i ∈ K) (n : i ≠ t) : f t ≠ f i :=
    hf _ _ ⟨n.symm,x,i,cross _ hi,fuse_here _ _,beyond i (away _ hi)⟩
  refine ⟨f,?_,far⟩
  intro i hi j hj q
  by_contra ne
  by_cases l : i = t
  · subst i;exact link _ hj (Ne.symm ne) q
  by_cases r : j = t
  · subst j;exact link _ hi ne q.symm
  exact far i j (away _ hi) (away _ hj) (all _ (Finset.mem_erase.mpr ⟨l,hi⟩)
    _ (Finset.mem_erase.mpr ⟨r,hj⟩) ne) q

end Xinghan.Plane
