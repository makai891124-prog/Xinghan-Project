import RimProbeBoxData

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

def bandTrace (a c d e f z : K) :=
  Box2.loop (spokeData a c z) (spokeData c d z) (spokeData d e z)
    (spokeData e f z) (spokeData f a z)

def bandLead (a c d e f : K) :=
  (a+c)^3 + (c+d)^3 + (d+e)^3 + (e+f)^3 + (f+a)^3

set_option maxHeartbeats 1600000 in
theorem bandTrace.quadratic [CharP K 2] (a c d e f z : K) :
    bandTrace a c d e f z =
      bandLead a c d e f * z^2 +
      (bandTrace a c d e f 1 + bandTrace a c d e f 0 + bandLead a c d e f) * z +
      bandTrace a c d e f 0 := by
  simp only [bandTrace,Box2.loop,Box2.times,Box2.trace,spokeData,bandLead]
  grind
end Frontier

end Xinghan.Plane
