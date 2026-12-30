import RimProbeFieldLevel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


variable [Fintype V] {p : Fin 5 → V}

variable {L J : List (V × V)} {d : ℕ}

theorem tipPairs.test (b : Hue ≃ K) (h : E.card + 8 = 3 * Fintype.card V)
    (w : ∀ f ∈ legalPanel E, rimCycleOK (f ∘ p)) :
    (∃ f ∈ legalPanel E, canClose p f) ↔
      ∃ m j, tipPairs E.toList m p % 2 = 1 ∧ (∑ v, m v) = 6 + 3 * j ∧
        16 * 4 ^ j ≤ (closable (legalPanel E) p).card ∧ ∀ v, m v ≤ 3 := by
  rw [(legalPanel.closed E).signal_iff b w]
  constructor
  · rintro ⟨t,u,k,g⟩
    have y := (openSignal.parity E t b p).mp u
    obtain ⟨j,c,d⟩ := tipPairs.layer h y
    exact ⟨t,j,y,c,d ▸ k,g⟩
  rintro ⟨t,j,u,r,y,g⟩
  refine ⟨t,(openSignal.parity E t b p).mpr u,?_,g⟩
  rwa [r,dotBudget.layer]

theorem tipCount.layer (h : E.card + 6 = 3 * Fintype.card V)
    (t : tipCount E.toList m % 2 = 1) :
    ∃ j, (∑ v, m v) = 6 + 3 * j ∧ dotBudget (∑ v, m v) = 16 * 4 ^ j := by
  obtain ⟨j,d⟩ := tipCount.budget (L:=E.toList) (m:=m) (by omega)
  rw [Finset.length_toList] at d
  have l : (∑ v, m v) = 6 + 3 * j := by omega
  exact ⟨j,l,l.symm ▸ (dotBudget.layer j)⟩
end Frontier

end Xinghan.Plane
