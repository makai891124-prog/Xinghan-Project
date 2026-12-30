import RimProbeBoxMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {D V A F : Type}
variable {h : (F × Fin 3) ≃ (A × Bool)} {e : A → V × V}

def triTied (H : F × Fin 3 → A × Bool) : Prop :=
  ∀ {J : Type} (c : A → J), (∀ i, c (H i).1 = c (H (roll3 i)).1) →
    ∀ a b, c a = c b

variable [Fintype F]

theorem triTied.one (t : triTied h) : nComp (triMap h).glink Set.univ ≤ 1 := by
  let G := triMap h
  let c := fun a => block G.glink (h.symm (a,false))
  have r (x : F × Fin 3) : c (h x).1 = block G.glink x := by
    have a : c (h x).1 = block G.glink (h.symm (h x)) := by
      generalize h x = w
      rcases w with ⟨a,_|_⟩
      · rfl
      have e : G.edge (h.symm (a,false)) = h.symm (a,true) := by
        change reverseArc h _ = _
        rw [reverseArc,h.apply_symm_apply]
        rfl
      exact (block_eq G.glinkC _ _).mpr (connect_of_rel (Or.inl e))
    rwa [h.symm_apply_apply] at a
  have f (i : F × Fin 3) : c (h i).1 = c (h (roll3 i)).1 := by
    rw [r,r]
    have l : G.node (roll3 i) = i := roll3.third i
    exact ((block_eq G.glinkC _ _).mpr (connect_of_rel (Or.inr (.inl l)))).symm
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  change nComp G.glink _ ≤ _
  rw [←count_parts]
  apply Fintype.card_le_one_iff.mpr
  intro a b
  obtain ⟨x,rfl⟩ := block_surj _ a
  obtain ⟨y,rfl⟩ := block_surj _ b
  rw [←r,←r]
  exact t c f _ _
end Frontier

end Xinghan.Plane
