import RimProbeWeaveSites

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

/-- If both directions are locked and there is no anchor guard, a
    transposition at a disagreement creates an odd projected walk. -/
theorem closestSolo.odd_walk (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (d : z i ≠ t i) (h : Equiv.swap (z i) (t i) (z x) ≠ t u) :
    CanUse R Quad ∨ ∃ k : ℕ, traceClock R z t (Equiv.swap (z i) (t i)) i i (2*k+1) := by
  have k : noPass z t x u (Equiv.swap (z i) (t i)) := by
    refine ⟨h,?_⟩
    intro w
    exact h (by rw [←w,Equiv.swap_apply_self])
  exact p.clock_or_colour m s a (Equiv.swap _ _).injective k d
    (Equiv.swap_apply_left _ _) (swap_lap d)
end Frontier

end Xinghan.Plane
