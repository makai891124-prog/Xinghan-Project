import RimProbePentagon

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

variable {Q : V → V → Prop} {r s h₀ : V}

/-- Contract an entire connected piece inside U while working with a drawing
    that may already have contracted something on the far side. -/
lemma extra_gather (tight : exactFence R S K)
    (side : U ⊆ S \ K) (hu : U.Nonempty) (hv : (S \ (U ∪ K)).Nonempty)
    (gate : fence R U K) (hr : Neighbours Q) (g : Drawn Q) (m : CoversNames Q S)
    (same : ∀ i ∈ U, ∀ j, R i j → Q i j) :
    ∃ x ∈ U, ∃ L, Neighbours L ∧ Drawn L ∧ CoversNames L S ∧
      (∀ i ∈ K, L x i) ∧ ∀ i j, outOf Q U i j → L i j := by
  obtain ⟨x,hx⟩ := hu
  have xs := (Finset.mem_sdiff.mp (side hx)).1
  have xp : x ∉ S \ U := fun e => (Finset.mem_sdiff.mp e).2 hx
  obtain ⟨W,hit,sub,draw,bound⟩ := gather_component hr g m xs xp
  have sw : W ⊆ U := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (sub hi)
    by_contra n
    exact b (Finset.mem_sdiff.mpr ⟨a,n⟩)
  refine ⟨x,hx,quotientAdj Q (gather x W),quotient_undirected hr _,draw,
    gather_keep _ xs m _,?_,fun i j d => fixed_edge hr
      (away_gather _ _ (mt (@sw i) d.2.1)) (away_gather _ _ (mt (@sw j) d.2.2)) d.1⟩
  intro j hj
  have off : j ∉ U := fun h => (Finset.mem_sdiff.mp (side h)).2 hj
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
    exact b (Finset.mem_union.mpr ((Finset.mem_union.mp yj).imp (fun t => sw t)
      (fun t => (Finset.mem_erase.mp t).2)))
  intro i hi k hk e
  have edge := same i (sw hi) _ e
  have nk := (Finset.mem_sdiff.mp (bound _ hi _ hk edge)).2
  refine Finset.mem_erase.mpr ⟨?_,gate _ (sw hi) _ nk e⟩
  rintro rfl
  exact no ⟨fun t => off (t ▸ hx),i,k,edge,here_gather _ _ hi,away_gather _ _ hk⟩

end Frontier

end Xinghan.Plane
