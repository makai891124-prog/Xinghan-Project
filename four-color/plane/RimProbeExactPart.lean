import RimProbeEvenGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R : V → V → Prop}
variable {S : Finset V} {P : V → Bool}
variable [Fintype D]

lemma region_part (h : Drawing G k R) {a b : D} (u : k a = k b) :
    block G.glink a = block G.glink b := by
  have v := (h.region a b).mp u
  clear u
  induction v with
  | refl => rfl
  | @tail y w _ r ih =>
    rw [←r]
    exact ih.trans ((block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkF y)))

theorem MaximalNet.one_part [Fintype V] (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) : nComp G.glink Set.univ ≤ 1 := by
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  rw [←count_parts]
  apply Fintype.card_le_one_iff.mpr
  intro i j
  obtain ⟨a,rfl⟩ := block_surj _ i
  obtain ⟨b,rfl⟩ := block_surj _ j
  let U := S.filter (fun x => ∃ v, k v = x ∧ block G.glink a = block G.glink v)
  by_contra e
  have ka : k a ∈ U := Finset.mem_filter.mpr
    ⟨label_in_set z.simple h m z.names a,a,rfl,rfl⟩
  have kb : k b ∉ U := by
    intro y
    obtain ⟨v,t,l⟩ := (Finset.mem_filter.mp y).2
    exact e (l.trans (region_part h t))
  apply z.five_connected (Finset.empty_subset _) (by simp)
  refine ⟨U,by simpa only [Finset.sdiff_empty] using (Finset.filter_subset _ S : U ⊆ S),⟨_,ka⟩,
    ⟨k b,Finset.mem_sdiff.mpr ⟨label_in_set z.simple h m z.names b,by simpa using kb⟩⟩,?_⟩
  intro x y w t u
  obtain ⟨v,r,l⟩ := (Finset.mem_filter.mp y).2
  obtain ⟨s,o,q⟩ := h.edge _ _ u
  exact (t (Finset.mem_filter.mpr ⟨(z.names _ _ u).2,G.edge s,q,
    l.trans ((region_part h (r.trans o.symm)).trans
      ((block_eq G.glinkC _ _).mpr (connect_of_rel (G.glinkE s))))⟩)).elim
end Frontier

end Xinghan.Plane
