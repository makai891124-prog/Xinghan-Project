import RimProbeAcrossB
import RimProbeAcrossC
import RimProbeAcrossD

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {u : Fin 7 → V} {T : Tables V} {E : Finset (V × V)}

lemma seven_nonnegative (u : Fin 7 → V) (T : Tables V) (w : Seven) :
    0 ≤ weightAt u T w := Int.natCast_nonneg _

variable [Fintype V]

/-- The sum is already forced to vanish by signed relations, before
    appealing to nonnegativity. -/
theorem TriangleDisk.pair_zero (h : TriangleDisk E u T) :
    weightAt u T (seven q0 q1 q0 q2 q1 q0 q1) + weightAt u T (seven q0 q1 q2 q0 q2 q0 q2) = 0 := by
  have h0 := h.at0101202
  have h1 := h.at0121212
  have h2 := h.at0203013
  have h3 := h.at0202123
  have h4 := h.at0212132
  have h5 := h.at0202313
  have h6 := h.at0232302
  have h7 := h.at0203030
  omega

theorem TriangleDisk.excluded (h : TriangleDisk E u T) :
    weightAt u T (seven q0 q1 q0 q2 q1 q0 q1) = 0 ∧ weightAt u T (seven q0 q1 q2 q0 q2 q0 q2) = 0 := by
  have r := h.pair_zero
  exact ⟨le_antisymm (by have d := seven_nonnegative u T (seven q0 q1 q2 q0 q2 q0 q2);omega)
    (seven_nonnegative _ _ _),le_antisymm (by have d := seven_nonnegative u T (seven q0 q1 q0 q2 q1 q0 q1);omega)
    (seven_nonnegative _ _ _)⟩

end Frontier

end Xinghan.Plane
