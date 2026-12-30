import Separation

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


/-- Collapse all vertices of a set to a specified surviving name. -/
def gather (x : V) (U : Finset V) (v : V) := if v ∈ U then x else v

lemma here_gather (x : V) (U : Finset V) {i : V} (hi : i ∈ U) :
    gather x U i = x := ite_eq_left hi

lemma away_gather (x : V) (U : Finset V) {i : V} (hi : i ∉ U) :
    gather x U i = i := ite_eq_right hi

lemma gather_more (x : V) (U : Finset V) {j : V} (v : V) :
    gather x (insert j U) v = fuse j x (gather x U v) := by
  by_cases hv : v ∈ U
  · rw [here_gather _ _ (Finset.mem_insert_of_mem hv),here_gather _ _ hv,fuse_there]
  · by_cases e : v = j
    · subst v
      rw [here_gather _ _ (Finset.mem_insert_self _ _),away_gather _ _ hv,fuse_here]
    · simp only [gather,fuse,Finset.mem_insert,e,hv,or_self,ite_false]

lemma gather_seed (hg : Drawn R) (x : V) : Drawn (quotientAdj R (gather x {x})) := by
  have same (i : V) : gather x {x} i = i := by
    by_cases h : i = x
    · subst i;exact here_gather _ _ (Finset.mem_singleton_self x)
    · exact away_gather _ _ (by simpa only [Finset.mem_singleton] using h)
  apply fewer_edges hg
  rintro _ _ ⟨_,i,j,e,rfl,rfl⟩
  rwa [same,same]

lemma grow_group {x i j : V} {U : Finset V} (g : Drawn (quotientAdj R (gather x U)))
    (hx : x ∈ U) (hi : i ∈ U) (hj : j ∉ U) (e : R j i) :
    Drawn (quotientAdj R (gather x (insert j U))) := by
  have ne : j ≠ x := fun t => hj (t.symm ▸ hx)
  have live : quotientAdj R (gather x U) j x :=
    ⟨ne,j,i,e,away_gather _ _ hj,here_gather _ _ hi⟩
  apply fewer_edges (collapse_edge g live ne)
  rintro _ _ ⟨d,a,b,ed,rfl,rfl⟩
  rw [gather_more _ _ (j:=j),gather_more _ _ (j:=j)] at d ⊢
  exact ⟨d,gather x U a,gather x U b,⟨fun t => d (congrArg (fuse j x) t),
    a,b,ed,rfl,rfl⟩,rfl,rfl⟩

theorem gather_component (hr : Neighbours R) (hg : Drawn R)
    {S K : Finset V} (hs : CoversNames R S) {x : V} (hx : x ∈ S) (nx : x ∉ K) :
    ∃ U : Finset V, x ∈ U ∧ U ⊆ S \ K ∧ Drawn (quotientAdj R (gather x U)) ∧
      ∀ i ∈ U, ∀ j, j ∉ U → R i j → j ∈ K := by
  let C := (S \ K).powerset.filter fun U => x ∈ U ∧ Drawn (quotientAdj R (gather x U))
  have first : {x} ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hx,nx⟩)),
    Finset.mem_singleton_self _,gather_seed hg x⟩
  obtain ⟨U,hu,top⟩ := Finset.exists_max_image C Finset.card ⟨_,first⟩
  obtain ⟨hu,hit,h⟩ := Finset.mem_filter.mp hu
  have sub := Finset.mem_powerset.mp hu
  refine ⟨U,hit,sub,h,?_⟩
  intro i hi j hj e
  by_contra outside
  have sub' := Finset.insert_subset (a:=j) (Finset.mem_sdiff.mpr ⟨(hs _ _ e).2,outside⟩) sub
  have new := grow_group h hit hi hj (hr.back _ _ e)
  have t := top _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr sub',Finset.mem_insert_of_mem hit,new⟩)
  rw [Finset.card_insert_of_notMem hj] at t
  omega

end Xinghan.Plane
