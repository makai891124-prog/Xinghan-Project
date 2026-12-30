import Drawing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable [Fintype D]

/-- Remove one dart, allowing its previous partner to become fixed.
    Nothing changes in the remaining face labels. -/
theorem bypass (h : Drawing G k R) (z : D)
    (survive : ∀ a b, R a b → ∃ i,
      k i = a ∧ k (G.edge i) = b ∧ i ≠ z ∧ G.edge i ≠ z) :
    Drawing (G.WalkupN z) (fun i => k i.val) R := by
  refine ⟨G.planar_WalkupN z h.planar,flip_skip h.flip z,?_,?_⟩
  · intro i j
    exact (h.region i.val j.val).trans (fconnect_skip z G.faceI i j).symm
  · intro a b e
    obtain ⟨i,hi,hj,ne,nf⟩ := survive _ _ e
    refine ⟨⟨i,ne⟩,hi,?_⟩
    change k (skip1 z G.edge i) = b
    rw [skip1_of_ne z nf,hj]

theorem needed (h : Drawing G k R) (m : Economical G R) (z : D) :
    ∃ a b, R a b ∧ ∀ i, k i = a → k (G.edge i) = b → i = z ∨ G.edge i = z := by
  by_contra no
  have keep (a b : V) (e : R a b) :
      ∃ i, k i = a ∧ k (G.edge i) = b ∧ i ≠ z ∧ G.edge i ≠ z := by
    by_contra ban
    apply no
    refine ⟨a,b,e,fun i hi hj => ?_⟩
    exact or_iff_not_imp_left.mpr fun ne => by
      by_contra nf
      exact ban ⟨i,hi,hj,ne,nf⟩
  have smaller := m _ ⟨WDart z,_,G.WalkupN z,_,bypass h z keep,rfl⟩
  have e := card_S_Walkup z
  omega

theorem all_live (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R) (z : D) :
    R (k z) (k (G.edge z)) := by
  obtain ⟨a,b,e,u⟩ := needed h m z
  obtain ⟨i,rfl,rfl⟩ := h.edge _ _ e
  rcases u i rfl rfl with rfl|rfl
  · exact e
  · rw [h.flip]
    exact hr.back _ _ e

theorem no_parallel (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    {x y : D} (a : k x = k y) (b : k (G.edge x) = k (G.edge y)) : x = y := by
  have ne : G.edge x ≠ y := by
    intro e
    have ed := hr.diff _ _ (all_live hr h m x)
    exact ed (a.trans (congrArg k e).symm)
  obtain ⟨i,j,t,u⟩ := needed h m y
  obtain ⟨z,rfl,rfl⟩ := h.edge _ _ t
  rcases u z rfl rfl with e|e
  · subst z
    exact (u x a b).resolve_right ne
  · subst y
    rw [h.flip] at b
    exact (h.flip x).symm.trans ((u (G.edge x) b ((congrArg k (h.flip x)).trans a)).resolve_left ne)

end Xinghan.Plane
