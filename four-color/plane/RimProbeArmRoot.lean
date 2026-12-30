import RimProbeArmLower

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {E : Finset (V × V)} {v : V} {m p : V → ℕ} {b : Hue ≃ K}

variable [Fintype V]

theorem fieldMoment.root (b : Hue ≃ K) (E : Finset (V × V)) (v : V)
    (g : fieldMoment E (legalPanel E) m b ≠ 0) :
    ∃ q, (∀ i, q i ≤ m i) ∧ (∑ i, q i) + 3 ≤ (∑ i, m i) ∧
      fieldMoment E (legalPanel E) (threeHere q v) b ≠ 0 := by
  rw [←shiftTotal.start b E v m] at g
  obtain ⟨q,r,t,u⟩ := shiftTotal.reduce b E v m _ _ g
  exact ⟨q,fun i => by simpa using (r i).2,by simpa using t,u⟩

theorem tipCount.root (v : V) (g : tipCount E.toList m % 2 = 1) :
    ∃ q, (∀ i, q i ≤ m i) ∧ (∑ i, q i) + 3 ≤ (∑ i, m i) ∧
      tipCount E.toList (threeHere q v) % 2 = 1 := by
  have t := (fieldMoment.parity _ _ TwoBits.naming).mpr g
  obtain ⟨q,x,y,z⟩ := fieldMoment.root TwoBits.naming E v t
  exact ⟨q,x,y,(fieldMoment.parity _ _ TwoBits.naming).mp z⟩
end Frontier

end Xinghan.Plane
