import RimProbeArmRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

lemma armCore.fold (b : Hue ≃ K) (a x l r y : K) (t : a ≠ y) (h : r ≠ y) :
    armCore a x l r y = if r = a then (x+l)*(a+y)^2 else 0 := by
  have := huePower.char b
  unfold armCore
  split
  next e => subst r; grind
  next e =>
    have k : a+y ≠ r+y := fun u => e (add_right_cancel u).symm
    rw [huePower.third b ((huePower.add_ne b).mpr t) ((huePower.add_ne b).mpr h) k,mul_zero]

def checkSide (b : Hue ≃ K) (w : Fin 5 → Hue) :=
  if w 3 = w 0 then (b (w 1)+b (w 2))*(b (w 0)+b (w 4))^2 else 0

theorem localTrace.side (b : Hue ≃ K) (w : Fin 5 → Hue) (g : rimCycleOK w) :
    localTrace b w atSide = checkSide b w := by
  have l : w 0 ≠ w 4 := (g 4).symm
  have t : w 1 ≠ w 2 := g 1
  have r : w 3 ≠ w 4 := g 3
  rw [localTrace.arm b w t,armCore.fold b _ _ _ _ _ (b.injective.ne l) (b.injective.ne r)]
  simp only [checkSide,b.injective.eq_iff]

theorem localTrace.equal_test (b : Hue ≃ K) (w : Fin 5 → Hue) (g : rimCycleOK w) :
    localTrace b w atSide ≠ 0 ↔ w 3 = w 0 := by
  have e : w 1 ≠ w 2 := g 1
  have l : w 0 ≠ w 4 := (g 4).symm
  rw [localTrace.side b w g,checkSide]
  split
  next t =>
    exact iff_of_true (mul_ne_zero ((huePower.add_ne b).mpr (b.injective.ne e))
      (pow_ne_zero _ ((huePower.add_ne b).mpr (b.injective.ne l)))) t
  next t => exact iff_of_false (not_not.mpr rfl) t
end Frontier

end Xinghan.Plane
