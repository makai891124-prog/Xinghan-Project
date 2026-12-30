import RimProbeStarInside

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

variable {U B : V → Prop} {w₁ w₂ w₃ : I → Hue}

theorem SealedDisk.outside_trip (z : SealedDisk E u T) (σ : Hue ≃ Hue)
    (t : ∀ r, (σ (w₁ r)).1 = true ↔ r = i ∨ r = j)
    (ij : i < j) (b : ¬ (k < i ∨ j < k)) (c : (σ (w₁ k)).1 = false)
    (r : ∀ a, (if a < i ∨ j < a then invert false (σ (w₁ a)) else σ (w₁ a)) = σ (w₂ a)) :
    bothWays T u (closedAt E (u k)) w₁ w₂ := by
  refine z.trip σ (i := i) (j := j) t ⟨ij,Or.inr rfl⟩ b c ?_
  funext a
  by_cases e : a < i ∨ j < a
  · rw [untilAt,ite_eq_left (show farSide i j a from e)]
    simpa only [comp_apply,ite_eq_left e] using r a
  rw [untilAt,ite_eq_right (show ¬farSide i j a from e)]
  simpa only [comp_apply,ite_eq_right e] using r a


end Frontier

end Xinghan.Plane
