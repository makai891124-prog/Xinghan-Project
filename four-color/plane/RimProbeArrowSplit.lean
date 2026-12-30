import RimProbeArrowLogic

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation
variable {U : Type} {r : U → U → Prop} {s : U → U} {C : U → Prop} {a b : U}

theorem MirrorArrows.extend (d : MirrorArrows r s) (u : ¬doubleBind r s) (T : Finset U) :
    ∃ C, Coherent r s C ∧ ∀ a ∈ T, C a ∨ C (s a) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => False,⟨fun _ _ _ e => e,fun _ e => e.elim⟩,by simp⟩
  | @insert a T _ ih =>
    obtain ⟨C,w,v⟩ := ih
    by_cases f : C a ∨ C (s a)
    · exact ⟨C,w,fun b t => (Finset.mem_insert.mp t).elim (fun e => e.symm ▸ f) (v b)⟩
    obtain ⟨i,j⟩ := not_or.mp f
    rcases d.take u a with l|l
    · refine ⟨_,w.add_path d j l,fun b t => ?_⟩
      rcases Finset.mem_insert.mp t with e|e
      · subst b
        exact .inl (.inr .refl)
      exact (v b e).imp Or.inl Or.inl
    have q : ¬C (s (s a)) := by rwa [d.invol]
    refine ⟨_,w.add_path d q l,fun b t => ?_⟩
    rcases Finset.mem_insert.mp t with e|e
    · subst b
      exact .inr (.inr .refl)
    exact (v b e).imp Or.inl Or.inl

theorem MirrorArrows.split_iff [Fintype U] (d : MirrorArrows r s) :
    splitArrows r s ↔ ¬doubleBind r s := by
  constructor
  · rintro ⟨C,w,v⟩ ⟨a,p,q⟩
    rcases v a with e|e
    · exact w.excludes _ e (w.along p e)
    exact w.excludes _ (w.along q e) e
  intro u
  obtain ⟨C,w,v⟩ := d.extend u Finset.univ
  exact ⟨C,w,fun a => v a (Finset.mem_univ _)⟩
end Frontier

end Xinghan.Plane
