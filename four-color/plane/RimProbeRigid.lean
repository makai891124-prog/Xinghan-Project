import RimProbeReadAll
import RimProbeReadE

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


def scale (u : Fin 6 → V) (T : Tables V) : ℤ := weightAt u T (six q0 q1 q0 q1 q0 q2)

def Proportions (u : Fin 6 → V) (T : Tables V) (a : ℤ) : Prop :=
  weightAt u T (six q0 q1 q0 q1 q0 q2) = a ∧
  weightAt u T (six q0 q1 q0 q1 q2 q3) = a ∧
  weightAt u T (six q0 q1 q0 q2 q1 q2) = a ∧
  weightAt u T (six q0 q1 q0 q2 q1 q3) = a ∧
  weightAt u T (six q0 q1 q0 q2 q3 q1) = 0 ∧
  weightAt u T (six q0 q1 q2 q0 q1 q2) = a ∧
  weightAt u T (six q0 q1 q2 q0 q1 q3) = 2 * a ∧
  weightAt u T (six q0 q1 q2 q0 q2 q1) = a ∧
  weightAt u T (six q0 q1 q2 q0 q2 q3) = a ∧
  weightAt u T (six q0 q1 q2 q0 q3 q1) = a ∧
  weightAt u T (six q0 q1 q2 q1 q0 q1) = a ∧
  weightAt u T (six q0 q1 q2 q1 q0 q2) = a ∧
  weightAt u T (six q0 q1 q2 q1 q0 q3) = 2 * a ∧
  weightAt u T (six q0 q1 q2 q1 q2 q3) = a ∧
  weightAt u T (six q0 q1 q2 q3 q0 q1) = a ∧
  weightAt u T (six q0 q1 q2 q3 q0 q3) = a ∧
  weightAt u T (six q0 q1 q2 q3 q1 q3) = a ∧
  weightAt u T (six q0 q1 q2 q3 q2 q3) = 0

set_option maxHeartbeats 800000 in
theorem Patch.rigid (h : Patch E u T) : Proportions u T (scale u T) := by
  unfold Proportions scale
  have e0 := h.test000101
  have e1 := h.test001001
  have e2 := h.test001010
  have e3 := h.test001011
  have e4 := h.test001101
  have e5 := h.test010001
  have e6 := h.test010010
  have e7 := h.test010011
  have e8 := h.test010100
  have e9 := h.test010101
  have e10 := h.test010110
  have e11 := h.test010111
  have e12 := h.test011001
  have e13 := h.test011010
  have e14 := h.test011011
  have e15 := h.test011101
  have z := h.eliminate
  omega

end Frontier

end Xinghan.Plane
