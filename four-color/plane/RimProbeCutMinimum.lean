import RimProbeCutMate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V]

theorem cutBound.low_mate (h : cutBound E t) (u : E.card = 3*t)
    (p : ∀ v, m v ≤ 3) (l : tipCount E.toList m % 2 = 1)
    (a : ∀ w, tipCount E.toList w % 2 = 1 → (∑ i, m i) ≤ ∑ i, w i) :
    dotTally m 2 ≤ dotTally m 1 := by
  have q := a _ ((h.parities u p).mpr l)
  have := dotMate.total m
  omega

omit [Fintype V] in
theorem arcPorts.twins (g : Neighbours R) (h : Drawn R) (u : CoversNames R S)
    (w : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S)
    (m : S → ℕ) (p : ∀ v, m v ≤ 3) :
    tipCount (arcPorts R S).toList (dotMate ∘ m) % 2 = 1 ↔
    tipCount (arcPorts R S).toList m % 2 = 1 := by
  obtain ⟨a,c⟩ := arcPorts.full_bound g h u w
  exact a.parities c p
end Frontier

end Xinghan.Plane
