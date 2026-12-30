import RimProbeSixBalance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {w a : Fin 6 → ℤ} {p q : ℤ}


theorem SixBalance.total_weight (h : SixBalance w a p q) :
    w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 7 * (p+q) := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  omega

theorem SixBalance.opposite_gap (h : SixBalance w a p q) :
    w 0 - w 3 = q - p ∧ w 1 - w 4 = p - q ∧ w 2 - w 5 = q - p := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  omega

/-- Two adjacent equal radial weights and one forbidden alternating start
    determine the remaining values, with p and q as the only parameters. -/
theorem SixBalance.pinned (h : SixBalance w a p q) (e : w 4 = w 5) (z : a 0 = 0) :
    a 1 = q ∧ a 2 = p ∧
    w 0 = p + 2*q ∧ w 1 = 2*p ∧ w 2 = 2*q ∧ w 3 = 2*p + q ∧
    w 4 = p + q ∧ w 5 = p + q := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := h
  omega

theorem SixBalance.split_mass (h : SixBalance w a p q) (e : w 4 = w 5) (z : a 0 = 0)
    (l : 0 < p) (r : 0 < q) :
    w 4 < w 0 ∧ w 4 < w 3 ∧ w 0 + w 3 = 3 * w 4 ∧ w 1 + w 2 = 2 * w 4 ∧
    w 0 < 2 * w 4 ∧ w 3 < 2 * w 4 := by
  have k := h.pinned e z
  omega

end Frontier

end Xinghan.Plane
