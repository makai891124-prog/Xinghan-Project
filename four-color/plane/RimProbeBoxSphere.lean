import RimProbeBoxTies

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {D V A F : Type}
variable {h : (F × Fin 3) ≃ (A × Bool)} {e : A → V × V}

variable [Fintype F] [Fintype A] [Fintype V]

lemma triMap.edge_floor (h : (F × Fin 3) ≃ (A × Bool)) :
    Fintype.card A ≤ fcard (triMap h).edge Set.univ := by
  have s : Surjective (fun i => (h i).1) := by
    intro a
    exact ⟨h.symm (a,false),by simp⟩
  refine (names_count (triMap h).edgeI s ?_).1
  intro i
  change (h (reverseArc h i)).1 = _
  rw [reverseArc,h.apply_symm_apply]
  rfl

omit [Fintype A] in
lemma triMap.node_floor (h : (F × Fin 3) ≃ (A × Bool)) :
    Fintype.card F ≤ fcard (triMap h).node Set.univ := by
  have s : Surjective (Prod.fst : F × Fin 3 → F) := fun a => ⟨(a,0),rfl⟩
  exact (names_count (triMap h).nodeI s (fun _ => rfl)).1

theorem triMap.sphere (t : triTied h) (l : follows h e)
    (s : Surjective (arcStart e))
    (d : Fintype.card A + Fintype.card F + Fintype.card V =
      2 + Fintype.card (F × Fin 3)) :
    (triMap h).Planar ∧ ∀ i j, triangleNames h e i = triangleNames h e j ↔
      (triMap h).cface i j := by
  have u := t.one
  have v := triMap.edge_floor h
  have w := triMap.node_floor h
  have q := names_count (triMap h).faceI (s.comp h.surjective) l.names
  have b := q.1
  have k := (triMap h).euler_le
  unfold Planar genus eulerLhs eulerRhs at *
  exact ⟨by omega,q.2 (by omega)⟩
end Frontier

end Xinghan.Plane
