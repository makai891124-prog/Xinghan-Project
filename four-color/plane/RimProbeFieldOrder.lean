import RimProbeFieldOrbit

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

theorem tipCount.sound (b : Hue ≃ K) (t : tipCount E.toList m % 2 = 1) :
    (legalPanel E).Nonempty := by
  have s := (fieldMoment.parity E m b).mpr t
  by_contra! g
  simp [fieldMoment,g] at s

theorem tipCount.test (b : Hue ≃ K) (h : E.card + 6 = 3 * Fintype.card V) :
    (legalPanel E).Nonempty ↔
      ∃ m j, tipCount E.toList m % 2 = 1 ∧ (∑ v, m v) = 6 + 3 * j ∧
        16 * 4 ^ j ≤ (legalPanel E).card ∧ ∀ v, m v ≤ 3 := by
  constructor
  · intro s
    have l (f) (u : f ∈ legalPanel E) := edgeReading.good b.injective
      ((legalPanel.closed E).legal f u)
    obtain ⟨m,d,k,g,_⟩ := sampleSum.detect b.injective (edgeReading E b) s l
    have y := (fieldMoment.parity E m b).mp d
    obtain ⟨j,c,a⟩ := tipCount.layer h y
    exact ⟨m,j,y,c,a ▸ k,g⟩
  rintro ⟨m,j,u,_⟩
  exact tipCount.sound b u
end Frontier

end Xinghan.Plane
