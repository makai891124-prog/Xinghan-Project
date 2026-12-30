import RimProbeAcrossA

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {u : Fin 7 → V} {T : Tables V} {E : Finset (V × V)}

lemma TriangleDisk.at0232302 [Fintype V] (h : TriangleDisk E u T) :
    weightAt u T (seven q0 q1 q2 q1 q2 q3 q1) =
    weightAt u T (seven q0 q1 q2 q1 q2 q0 q1) := by
  let w := (seven q0 q2 q3 q2 q3 q0 q2)
  have a := h.cut w false
  change (weightAt u T (prefix7 w 1) - weightAt u T (prefix7 w 0)) + ((0 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + ((weightAt u T (prefix7 w 6) - weightAt u T (prefix7 w 5)) + ((0 : ℤ))))))) = 0 at a
  have d :
    weightAt u T (prefix7 w 1) +
      weightAt u T (prefix7 w 6) =
    weightAt u T (prefix7 w 0) +
      weightAt u T (prefix7 w 5) := by omega
  rw [h.relabel (t:=(prefix7 w 0)) (s:=(seven q0 q1 q2 q1 q2 q0 q1))
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩) (seven_ext rfl rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(prefix7 w 1)) (s:=(seven q0 q1 q2 q1 q2 q3 q1))
      (perm6 q3 q0 q1 q2 (palette q1 q2 q3 q0) ⟨rfl,rfl,rfl,rfl⟩) (seven_ext rfl rfl rfl rfl rfl rfl rfl),
    h.vacant (t:=(prefix7 w 5)) q0 q1 q3 (by unfold triangleRoom w; decide),
    h.vacant (t:=(prefix7 w 6)) q0 q1 q3 (by unfold triangleRoom w; decide)] at d
  omega

lemma TriangleDisk.at0203030 [Fintype V] (h : TriangleDisk E u T) :
    weightAt u T (seven q0 q1 q2 q1 q2 q1 q2) =
    weightAt u T (seven q0 q1 q0 q1 q2 q1 q2) := by
  let w := (seven q0 q2 q0 q3 q0 q3 q0)
  have a := h.cut w true
  change (0 : ℤ) + ((weightAt u T (prefix7 w 2) - weightAt u T (prefix7 w 1)) + ((0 : ℤ) + ((weightAt u T (prefix7 w 4) - weightAt u T (prefix7 w 3)) + ((0 : ℤ) + ((weightAt u T (prefix7 w 6) - weightAt u T (prefix7 w 5)) + ((0 : ℤ))))))) = 0 at a
  have d :
    weightAt u T (prefix7 w 2) +
      weightAt u T (prefix7 w 4) +
      weightAt u T (prefix7 w 6) =
    weightAt u T (prefix7 w 1) +
      weightAt u T (prefix7 w 3) +
      weightAt u T (prefix7 w 5) := by omega
  rw [h.vacant (t:=(prefix7 w 1)) q3 q1 q2 (by unfold triangleRoom w; decide),
    h.relabel (t:=(prefix7 w 2)) (s:=(seven q0 q1 q2 q1 q2 q1 q2))
      (perm6 q2 q0 q3 q1 (palette q1 q3 q0 q2) ⟨rfl,rfl,rfl,rfl⟩) (seven_ext rfl rfl rfl rfl rfl rfl rfl),
    h.relabel (t:=(prefix7 w 3)) (s:=(seven q0 q1 q0 q1 q2 q1 q2))
      (perm6 q2 q0 q3 q1 (palette q1 q3 q0 q2) ⟨rfl,rfl,rfl,rfl⟩) (seven_ext rfl rfl rfl rfl rfl rfl rfl),
    h.vacant (t:=(prefix7 w 4)) q0 q3 q2 (by unfold triangleRoom w; decide),
    h.vacant (t:=(prefix7 w 5)) q0 q3 q2 (by unfold triangleRoom w; decide),
    h.vacant (t:=(prefix7 w 6)) q2 q0 q3 (by unfold triangleRoom w; decide)] at d
  omega

end Frontier

end Xinghan.Plane
