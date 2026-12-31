import RimProbeCutUnit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def commonBits (E : Finset (V × V)) (t : ℕ) : Prop :=
  ∃ x y, maximalBits E t x ∧ maximalBits E t y ∧ maximalBits E t (shadeMix x y)

theorem commonBits.colour [Fintype V] (h : cutBound E t) (u : E.card = 3*t) :
    commonBits E t ↔ (legalPanel E).Nonempty := by
  constructor
  · rintro ⟨x,y,d⟩
    exact ⟨shadeHue x y,legalPanel.mem.mpr ((h.triple u _ _).mpr d)⟩
  rintro ⟨a,d⟩
  exact ⟨fun v => (a v).1,fun v => (a v).2,(h.triple u _ _).mp (legalPanel.mem.mp d)⟩


theorem arcPorts.full_bound (g : Neighbours R) (h : Drawn R) (u : CoversNames R S)
    (w : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    cutBound (arcPorts R S) (S.card - 2) ∧ (arcPorts R S).card = 3*(S.card - 2) := by
  rw [Fintype.card_coe] at w
  refine ⟨?_,by omega⟩
  by_cases k : 3 ≤ S.card
  · exact arcPorts.bounded g h u k
  intro x
  have := shadeCount.both (arcPorts R S) x
  omega

theorem arcPorts.shrink (g : Neighbours R) (h : Drawn R) (u : CoversNames R S)
    (w : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    commonBits (arcPorts R S) (S.card - 2) ↔ oddRow (arcPorts R S) := by
  obtain ⟨a,c⟩ := arcPorts.full_bound g h u w
  rw [commonBits.colour a c,arcPorts.palette g u,arcPorts.odd g u w]
end Frontier

end Xinghan.Plane
