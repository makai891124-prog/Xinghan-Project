import RimProbeArmExpand

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

def atSide (d : InSpot) := if d = some 1 then (1:ℕ) else 0

omit [IsDomain K] in
lemma atSide.reading (b : Hue ≃ K) (h : InSpot → Hue) :
    spotReading atSide b h = b (h (some 1)) := by
  simp [spotReading,atSide]

theorem localTrace.arm (b : Hue ≃ K) (w : Fin 5 → Hue) (u : w 1 ≠ w 2) :
    localTrace b w atSide = armCore (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) (b (w 4)) := by
  unfold localTrace
  rw [←Equiv.sum_comp sixBeads,←armFlow.total b]
  simp only [atSide.reading]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [armFlow.expand b _ _ _ _ _ _ (b.injective.ne u)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rfl
end Frontier

end Xinghan.Plane
