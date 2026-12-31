import RimProbeCutAgree

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def ThreeCutsGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S →
    commonBits (arcPorts R S) (S.card - 2)

theorem three_cuts_iff : ThreeCutsGoal ↔ OddRowGoal := by
  constructor
  · intro v V _ R S g h u w
    exact (arcPorts.shrink g h u w).mp (v R S g h u w)
  intro v V _ R S g h u w
  exact (arcPorts.shrink g h u w).mpr (v R S g h u w)

theorem real_plane_of_three_cuts (v : ThreeCutsGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_odd_row (three_cuts_iff.mp v)

theorem arcPorts.flat_weight (g : Neighbours R) (h : Drawn R) (u : CoversNames R S)
    (w : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (m : S → ℕ) :
    fieldMoment (arcPorts R S) (legalPanel (arcPorts R S)) m TwoBits.naming =
      ∑ f ∈ legalPanel (arcPorts R S), spotReading m TwoBits.naming f := by
  obtain ⟨a,c⟩ := arcPorts.full_bound g h u w
  exact a.indicator c m
end Frontier

end Xinghan.Plane
