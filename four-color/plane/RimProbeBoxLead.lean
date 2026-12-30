import RimProbeBoxCenter

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K]

lemma bandLead.edge (b : Hue ≃ K) (u v : Hue) (t : u ≠ v) : (b u + b v)^3 = 1 := by
  rw [←huePower.minus b]
  exact huePower.cube b (sub_ne_zero.mpr (b.injective.ne t))

theorem bandLead.proper (b : Hue ≃ K) {w : Fin 5 → Hue} (g : rimCycleOK w) :
    bandLead (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) (b (w 4)) = 1 := by
  unfold bandLead
  rw [bandLead.edge b (w 0) (w 1) (g 0),bandLead.edge b (w 1) (w 2) (g 1),
    bandLead.edge b (w 2) (w 3) (g 2),bandLead.edge b (w 3) (w 4) (g 3),bandLead.edge b (w 4) (w 0) (g 4)]
  have := huePower.char b
  grind
end Frontier

end Xinghan.Plane
