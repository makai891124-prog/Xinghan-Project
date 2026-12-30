import RimProbeBoxSpoke

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K]

theorem spokeBox.total (b : Hue ≃ K) (u v z : K) :
    Box2.total (fun i => spokeBox u v z (b i)) = spokeData u v z := by
  have := huePower.char b
  obtain ⟨r,s,t⟩ := spokeWeight.first b u v z
  have d (a : K) :
      (∑ i, spokeWeight u v z (b i) * (b i + a)) = (u+v+z) + a := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,r,s,one_mul]
  have e (x w : K) : w * (x+u) * (x+v) = w * x^2 + (w*x)*(u+v) + w*(u*v) := by
    ring
  simp only [Box2.total,spokeBox,barBox,spokeData,Box2.mk.injEq,d,r]
  refine ⟨by grind,trivial,?_,by grind⟩
  simp only [e,Finset.sum_add_distrib,←Finset.sum_mul,r,s,t]
  grind
end Frontier

end Xinghan.Plane
