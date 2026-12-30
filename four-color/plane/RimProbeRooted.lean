import RimProbeCrown

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {A : V → Prop} {m : V → V}
variable {x a b c d i j : V}


/-- Each nontrivial fibre grows along L towards a fixed root. -/
structure RootedMap (R L : V → V → Prop) (A : V → Prop) (m : V → V) : Prop where
  drawn : Drawn (quotientAdj R m)
  fix : ∀ i, A i → m i = i
  stay : ∀ i, A (m i) ∨ m i = i
  path : ∀ i, connect L (m i) i

lemma root_start (h : Drawn R) (A : V → Prop) (L : V → V → Prop) :
    RootedMap R L A id := by
  refine ⟨fewer_edges h ?_,fun _ _ => rfl,fun _ => .inr rfl,fun _ => connect_refl _⟩
  rintro i j ⟨_,v,w,t,rfl,rfl⟩
  exact t

lemma quotient_step (h : Drawn (quotientAdj R m)) (t : R i j) (e : m i ≠ m j) :
    Drawn (quotientAdj R (fuse (m i) (m j) ∘ m)) := by
  have z : quotientAdj R m (m i) (m j) := ⟨e,i,j,t,rfl,rfl⟩
  apply fewer_edges (collapse_edge h z e)
  rintro _ _ ⟨r,a,b,v,rfl,rfl⟩
  exact ⟨r,m a,m b,⟨fun k => r (congrArg (fuse (m i) (m j)) k),a,b,v,rfl,rfl⟩,rfl,rfl⟩

lemma RootedMap.extend (h : RootedMap R L A m) (v : A (m i)) (w : ¬A (m j))
    (p : L i j) (q : R j i) : RootedMap R L A (fuse (m j) (m i) ∘ m) := by
  have e : m j ≠ m i := fun r => w (r.symm ▸ v)
  have s (k : V) (r : A (m k)) :
      (fuse (m j) (m i) ∘ m) k = m k := by
    rw [comp_apply,fuse,ite_eq_right]
    exact fun t => w (t ▸ r)
  refine ⟨quotient_step h.drawn q e,?_,?_,?_⟩
  · intro k r
    exact (s k (by rwa [h.fix k r])).trans (h.fix k r)
  · intro k
    by_cases r : m k = m j
    · left
      rwa [comp_apply,r,fuse_here]
    rw [comp_apply,fuse,ite_eq_right r]
    exact h.stay k
  intro k
  by_cases r : m k = m j
  · have t : ¬ A (m k) := by rwa [r]
    have l : k = j := ((h.stay k).resolve_left t).symm.trans
      (r.trans ((h.stay j).resolve_left w))
    subst k
    rw [comp_apply,fuse_here]
    exact connect_trans (h.path i) (connect_of_rel p)
  rw [comp_apply,fuse,ite_eq_right r]
  exact h.path k

end Frontier

end Xinghan.Plane
