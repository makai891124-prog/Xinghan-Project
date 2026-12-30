import RimProbeArmPolar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

lemma spokeWeight.square (b : Hue ≃ K) (e : u ≠ v) (z t : K) :
    (t+u)*(t+v)*spokeWeight u v z t = (u+v)^2*spokeWeight u v z t := by
  have := huePower.char b
  by_cases a : t+u = 0
  · simp [spokeWeight,a]
  by_cases c : t+v = 0
  · simp [spokeWeight,c]
  have l : t+u ≠ t+v := fun h => e (add_left_cancel h)
  have p := huePower.third b a c l
  have q : (t+u)*(t+v) = (u+v)^2 := by grind
  rw [q]

theorem spokeBox.move (b : Hue ≃ K) (e : u ≠ v) (z t : K) :
    (spokeData u v 0).times (spokeBox u v z t) =
      barBox (t+u) (t+v) (spokeWeight u v z t * t) := by
  have := huePower.char b
  have a := spokeWeight.square b e z t
  have d : (t+u)*t*spokeWeight u v z t = (u+v)^2*spokeWeight u v z t +
      (t+u)*v*spokeWeight u v z t := by grind
  simp only [spokeBox,Box2.times,spokeData,barBox,Box2.mk.injEq]
  grind
end Frontier

end Xinghan.Plane
