import RimProbeBoxSphere

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {D V A F : Type}
variable {h : (F × Fin 3) ≃ (A × Bool)} {e : A → V × V}

def fromEdge (E : Finset (V × V)) (v w : V) : Prop :=
  (v,w) ∈ E ∨ (w,v) ∈ E

lemma fromEdge.simple {E : Finset (V × V)} [Fintype V]
    (s : (legalPanel E).Nonempty) : Neighbours (fromEdge E) := by
  obtain ⟨a,u⟩ := s
  refine ⟨fun _ _ e => e.elim .inr .inl,?_⟩
  intro i j t r
  subst j
  exact (legalPanel.mem.mp u) _ (t.elim id id) rfl

variable [Fintype F] [Fintype A] [Fintype V]

theorem triMap.drawn (t : triTied h) (l : follows h e)
    (s : Surjective (arcStart e)) {E : Finset (V × V)} (k : ∀ w ∈ E, ∃ i, e i = w)
    (d : Fintype.card A + Fintype.card F + Fintype.card V =
      2 + Fintype.card (F × Fin 3)) : Drawn (fromEdge E) := by
  obtain ⟨p,c⟩ := triMap.sphere t l s d
  refine use_drawing (G:=triMap h) (k:=triangleNames h e)
    ⟨p,reverseArc.twice h,c,?_⟩
  intro x y a
  have q (i : A) (b : Bool) :
      triangleNames h e (h.symm (i,b)) = arcStart e (i,b) ∧
      triangleNames h e ((triMap h).edge (h.symm (i,b))) = arcStart e (i,!b) := by
    simp [triangleNames,triMap,reverseArc,flipArc]
  rcases a with a|a
  · obtain ⟨i,u⟩ := k _ a
    refine ⟨h.symm (i,false),?_⟩
    simpa [arcStart,u] using q i false
  obtain ⟨i,u⟩ := k _ a
  refine ⟨h.symm (i,true),?_⟩
  simpa [arcStart,u] using q i true
end Frontier

end Xinghan.Plane
