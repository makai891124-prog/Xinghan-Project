import RimProbeFieldNames

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {S : Finset V}
variable {x : V} {p : Fin 5 → V} {f : V → Hue}

/-- No initial colouring or count of colourings is supplied. -/
def oddRow {U : Type} (E : Finset (U × U)) [Fintype U] : Prop :=
  ∃ m j, tipCount E.toList m % 2 = 1 ∧ (∑ v, m v) = 6 + 3 * j ∧ ∀ v, m v ≤ 3

theorem arcPorts.odd (g : Neighbours R) (s : CoversNames R S)
    (h : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    oddRow (arcPorts R S) ↔ CanUse R Quad := by
  rw [←arcPorts.palette g s]
  constructor
  · rintro ⟨m,j,u,_⟩
    exact tipCount.sound TwoBits.naming u
  intro u
  obtain ⟨m,j,d,k,_,l⟩ := (tipCount.test TwoBits.naming h).mp u
  exact ⟨m,j,d,k,l⟩

def OddRowGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S → oddRow (arcPorts R S)

theorem odd_row_iff : OddRowGoal ↔ SignGoal := by
  constructor
  · intro l
    apply signs_of_remaining
    intro V _ R S z _ _ _
    have u := l R S z.simple z.drawn z.names z.port_size
    exact z.failure ((arcPorts.odd z.simple z.names z.port_size).mp u)
  intro sol V _ R S g h s d
  exact (arcPorts.odd g s d).mpr (colours_of_signs sol g h)

theorem real_plane_of_odd_row (l : OddRowGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (odd_row_iff.mp l)
end Frontier

end Xinghan.Plane
