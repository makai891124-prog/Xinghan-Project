import RimProbeExchangeEdge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R L : V → V → Prop}
variable {x a b c v w : V} {S : Finset V}

variable {K : Finset V} {Q : V → V → Prop}

lemma preserve_fuse (r : Neighbours L) (n : ¬ L v w) (e : L a b) :
    fuse v w a ≠ fuse v w b := by
  by_cases u : a = v
  · subst a
    have d := (r.diff _ _ e).symm
    rw [fuse_here,show fuse v w b = b from ite_eq_right d]
    exact fun t => n (t.symm ▸ e)
  by_cases t : b = v
  · subst b
    rw [fuse_here,show fuse v w a = a from ite_eq_right u]
    exact fun t => n (t ▸ r.back _ _ e)
  rw [show fuse v w a = a from ite_eq_right u,show fuse v w b = b from ite_eq_right t]
  exact r.diff _ _ e

/-- An equality between two vertices of a smaller graph can be
    prescribed if they are nonadjacent and a larger drawing supplies a link. -/
theorem fuse_on_extra (z : CriticalNet R S) (k : K ⊂ S)
    (d : Neighbours Q) (p : Drawn Q) (n : CoversNames Q K) (e : Q v w)
    (r : Neighbours L) (t : ∀ i j, L i j → Q i j) (m : ¬ L v w) :
    ∃ f : V → Hue, ProperOn L f ∧ f v = f w := by
  have b (i) (a : i ∈ K) : fuse v w i ∈ K := by
    unfold fuse
    split
    · exact (n _ _ e).2
    exact a
  have c : CoversNames (contractAt Q v w) K := by
    rintro _ _ ⟨_,i,j,l,rfl,rfl⟩
    exact ⟨b _ (n _ _ l).1,b _ (n _ _ l).2⟩
  obtain ⟨g,u⟩ := palette_iff.mp (z.smaller k (quotient_undirected d (fuse v w))
    (collapse_edge p e (d.diff _ _ e)) c)
  refine ⟨g ∘ fuse v w,fun i j a => ?_,congrArg g ((fuse_here _ _).trans (fuse_there _ _).symm)⟩
  exact u _ _ ⟨preserve_fuse r m a,i,j,t i j a,rfl,rfl⟩

lemma fold_contains (s : ∀ i j, omitAt R x i j → L i j) (a b : V) :
    ∀ i j, joinedGraph R x a b i j → joinedGraph L x a b i j := by
  rintro _ _ ⟨d,i,j,r,rfl,rfl⟩
  exact ⟨d,i,j,⟨r.1,r.2.1,s _ _ r⟩,rfl,rfl⟩

end Frontier

end Xinghan.Plane
