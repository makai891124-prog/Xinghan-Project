import RimProbeRiseQuota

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

/-- A proper five-cycle has a colour appearing only once. -/
lemma rimCycleOK.unique_colour {h : Fin 5 → Hue} (g : rimCycleOK h) :
    ∃ k, ∀ j, h k = h j → j = k := by
  have a : h 0 ≠ h 1 := g 0
  have b : h 1 ≠ h 2 := g 1
  have c : h 2 ≠ h 3 := g 2
  have d : h 3 ≠ h 4 := g 3
  have e : h 4 ≠ h 0 := g 4
  have list (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  by_cases u : h 0 = h 2
  · by_cases v : h 3 = h 1
    · refine ⟨4,?_⟩
      intro j k
      rcases list j with rfl|rfl|rfl|rfl|rfl <;> grind
    refine ⟨3,?_⟩
    intro j k
    rcases list j with rfl|rfl|rfl|rfl|rfl <;> grind
  by_cases v : h 0 = h 3
  · by_cases w : h 2 = h 4
    · refine ⟨1,?_⟩
      intro j k
      rcases list j with rfl|rfl|rfl|rfl|rfl <;> grind
    refine ⟨2,?_⟩
    intro j k
    rcases list j with rfl|rfl|rfl|rfl|rfl <;> grind
  refine ⟨0,?_⟩
  intro j k
  rcases list j with rfl|rfl|rfl|rfl|rfl <;> grind

end Frontier

end Xinghan.Plane
