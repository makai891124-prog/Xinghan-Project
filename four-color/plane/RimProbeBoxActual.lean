import RimProbeBoxOrient

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}
variable {g : V ≃ W}

lemma aroundBelt.moves (n : ℕ) (i : Fin (n+3)) : i+1 ≠ i := by
  intro t
  have u : (1 : Fin (n+3)) = 0 := add_left_cancel (t.trans (add_zero _).symm)
  have v := congrArg Fin.val u
  rw [Fin.val_one,Fin.val_zero] at v
  omega

theorem aroundBelt.single (n : ℕ) : singleWall (aroundBelt n) :=
  bandGraph.single (beltBase.single (aroundBelt.moves n)) _

theorem aroundBelt.actual (n : ℕ) :
    Neighbours (fromEdge (aroundBelt n)) ∧ Drawn (fromEdge (aroundBelt n)) ∧
    CoversNames (fromEdge (aroundBelt n)) Finset.univ ∧
    (arcPorts (fromEdge (aroundBelt n)) Finset.univ).card + 6 =
      3 * Fintype.card ↥(Finset.univ : Finset (necklace n)) ∧
    oddRow (arcPorts (fromEdge (aroundBelt n)) Finset.univ) ∧
    ∀ m, tipCount (arcPorts (fromEdge (aroundBelt n)) Finset.univ).toList m % 2 = 1 →
      n+3 ≤ (∑ v, m v) := by
  obtain ⟨q,v,r,l⟩ := aroundBelt.unbounded n
  have z := fromEdge.simple v
  have a := (aroundBelt.single n).normalize z
  have u : CoversNames (fromEdge (aroundBelt n)) Finset.univ :=
    fun _ _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩
  have k : (arcPorts (fromEdge (aroundBelt n)) Finset.univ).card + 6 =
      3 * Fintype.card ↥(Finset.univ : Finset (necklace n)) := by
    rw [a.card,Fintype.card_coe,Finset.card_univ]
    exact q
  refine ⟨z,aroundBelt.plane n,u,k,?_,?_⟩
  · apply (arcPorts.odd z u k).mpr
    apply (arcPorts.palette z u).mp
    obtain ⟨f,t⟩ := v
    refine ⟨fun i => f i,legalPanel.mem.mpr ((arcPorts.proper z).mpr ?_)⟩
    rintro i j (d|d)
    · exact legalPanel.mem.mp t _ d
    exact (legalPanel.mem.mp t _ d).symm
  intro m t
  exact (r _ ((a.tips _).mp t)).trans_eq
    (Fintype.sum_equiv (allNames (necklace n)) _ _ (fun _ => rfl))
end Frontier

end Xinghan.Plane
