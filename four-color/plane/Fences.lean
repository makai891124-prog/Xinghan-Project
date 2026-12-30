import FourAcross

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

def fence (R : V → V → Prop) (U K : Finset V) :=
  ∀ i ∈ U, ∀ j, j ∉ U → R i j → j ∈ K

def separatedBy (R : V → V → Prop) (S K : Finset V) :=
  ∃ U : Finset V, U ⊆ S \ K ∧ U.Nonempty ∧ (S \ (U ∪ K)).Nonempty ∧ fence R U K

def exactFence (R : V → V → Prop) (S K : Finset V) :=
  ∀ J ⊂ K, ¬ separatedBy R S J

theorem complement_fence (z : CriticalNet R S)
    (h : fence R U K) : fence R (S \ (U ∪ K)) K := by
  intro i hi j hj e
  by_contra off
  have out := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_sdiff.mp hi).2)
  have ju : j ∈ U := by
    by_contra n
    exact hj (Finset.mem_sdiff.mpr ⟨(z.names _ _ e).2,mt Finset.mem_union.mp (not_or.mpr ⟨n,off⟩)⟩)
  exact out.2 (h _ ju _ out.1 (z.simple.back _ _ e))

lemma component_touches (hr : Neighbours R) (hg : Drawn R) (hs : CoversNames R S)
    (tight : exactFence R S K) (side : U ⊆ S \ K) (hu : U.Nonempty)
    (hv : (S \ (U ∪ K)).Nonempty) (h : fence R U K) :
    ∃ (x : V) (W : Finset V), x ∈ W ∧ W ⊆ U ∧ Drawn (quotientAdj R (gather x W)) ∧
      ∀ j ∈ K, ∃ i ∈ W, R i j := by
  obtain ⟨x,hx⟩ := hu
  have xs := (Finset.mem_sdiff.mp (side hx)).1
  have xp : x ∉ S \ U := fun e => (Finset.mem_sdiff.mp e).2 hx
  obtain ⟨W,hit,sub,draw,bound⟩ := gather_component hr hg hs xs xp
  have sw : W ⊆ U := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (sub hi)
    by_contra n
    exact b (Finset.mem_sdiff.mpr ⟨a,n⟩)
  refine ⟨x,W,hit,sw,draw,?_⟩
  intro j hj
  by_contra no
  apply tight (K.erase j) (Finset.erase_ssubset hj)
  refine ⟨W,?_,⟨x,hit⟩,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (side (sw hi))
    exact Finset.mem_sdiff.mpr ⟨a,fun t => b (Finset.mem_erase.mp t).2⟩
  · obtain ⟨y,hy⟩ := hv
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hy
    refine ⟨y,Finset.mem_sdiff.mpr ⟨a,?_⟩⟩
    intro yj
    apply b
    exact Finset.mem_union.mpr ((Finset.mem_union.mp yj).imp (fun t => sw t)
      (fun t => (Finset.mem_erase.mp t).2))
  · intro i hi k hk e
    have nk := (Finset.mem_sdiff.mp (bound _ hi _ hk e)).2
    exact Finset.mem_erase.mpr ⟨fun q => no ⟨i,hi,q ▸ e⟩,h _ (sw hi) _ nk e⟩

end Xinghan.Plane
