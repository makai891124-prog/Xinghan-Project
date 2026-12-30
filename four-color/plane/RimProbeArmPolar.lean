import RimProbeArmTrace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

def armFlow (a x l r y z : K) :=
  Box2.loop (spokeData a x z) ((spokeData x l 0).times (spokeData x l z))
    (spokeData l r z) (spokeData r y z) (spokeData y a z)

def armCore (a x l r y : K) :=
  (x+l) * ((a+y)^2 + (a+y)*(r+y) + (r+y)^2)

set_option maxHeartbeats 2200000 in
lemma armFlow.polar [CharP K 2] (a x l r y u v : K) :
    armFlow a x l r y 0 + armFlow a x l r y u + armFlow a x l r y v +
    armFlow a x l r y (u+v) = armCore a x l r y * (u*v*(u+v)) +
      (x+l)*(u^4*v+v^4*u) := by
  simp only [armFlow,Box2.loop,Box2.times,Box2.trace,spokeData,armCore]
  grind

theorem armFlow.total [IsDomain K] (b : Hue ≃ K) (a x l r y : K) :
    (∑ i, armFlow a x l r y (b i)) = armCore a x l r y := by
  have := huePower.char b
  obtain ⟨u,v,d,t,k,h⟩ := huePower.four_terms b
  rw [h (armFlow a x l r y),armFlow.polar,huePower.triangle b d t k,
    huePower.frobenius b,huePower.frobenius b]
  grind
end Frontier

end Xinghan.Plane
