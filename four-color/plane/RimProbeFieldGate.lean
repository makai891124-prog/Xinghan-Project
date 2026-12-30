import RimProbeFieldVacant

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


variable {w : Fin 5 → Hue}

lemma rimAvoids.score (b : Hue ≃ K) (h : rimCycleOK w) (t : rimAvoids w i) :
    fivePairs (b ∘ w) = fiveAvoid (b ∘ w) (b i) := by
  rw [←fiveAvoid.sum b]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ u
  by_contra s
  exact u (rimAvoids.unique h ((fiveAvoid.nonzero b _ _).mp s) t)

theorem rimCycleOK.opens (h : rimCycleOK w) (b : Hue ≃ K) :
    fivePairs (b ∘ w) ≠ 0 ↔ ∃ i, rimAvoids w i := by
  constructor
  · contrapose!
    intro l
    rw [←fiveAvoid.sum b]
    apply Finset.sum_eq_zero
    intro i _
    by_contra t
    exact l i ((fiveAvoid.nonzero b _ _).mp t)
  rintro ⟨i,t⟩
  rw [rimAvoids.score b h t]
  exact (fiveAvoid.nonzero b _ _).mpr t

theorem rimCycleOK.shut (h : rimCycleOK w) (b : Hue ≃ K) :
    fivePairs (b ∘ w) = 0 ↔ Surjective w := by
  rw [←not_ne_iff,h.opens b]
  simp [Surjective,rimAvoids]
end Frontier

end Xinghan.Plane
