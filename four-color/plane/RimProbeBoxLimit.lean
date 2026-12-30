import RimProbeBoxActual

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}
variable {g : V ≃ W}

def RowCeiling (d : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S →
    oddRow (arcPorts R S) →
      ∃ m, tipCount (arcPorts R S).toList m % 2 = 1 ∧ (∑ v, m v) ≤ d

theorem no_row_ceiling (d : ℕ) : ¬ RowCeiling d := by
  intro l
  obtain ⟨a,b,c,e,f,g⟩ := aroundBelt.actual d
  obtain ⟨m,u,v⟩ := l _ _ a b c e f
  have w := g m u
  omega

theorem no_fixed_layers (r : ℕ) :
    ∃ n, let E := arcPorts (fromEdge (aroundBelt n)) Finset.univ
         oddRow E ∧ ∀ m, tipCount E.toList m % 2 = 1 →
           ∃ j, r < j ∧ (∑ v, m v) = 6 + 3*j := by
  let n := 3*r + 4
  obtain ⟨_,_,_,e,f,g⟩ := aroundBelt.actual n
  refine ⟨n,f,?_⟩
  intro m u
  have w := g m u
  obtain ⟨j,h,_⟩ := tipCount.layer e u
  exact ⟨j,by omega,h⟩
end Frontier

end Xinghan.Plane
