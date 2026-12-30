import RimProbeBoxFactor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

variable [IsDomain K] [Fintype V] [Fintype I]

theorem bandGraph.total (b : Hue ≃ K) (t : gateApart p)
    (E : Finset (V × V)) (m : Patched V I → ℕ) :
    fieldMoment (bandGraph E p) (legalPanel (bandGraph E p)) m b =
      ∑ f ∈ legalPanel E, (spotReading (outsideDots m) b f * edgeReading E b f) *
        ∏ i, localTrace b (f ∘ p i) (insideDots m i) := by
  let : DecidableEq (Patched V I) := fun _ _ => Classical.propDecidable _
  rw [fieldMoment.every,←Equiv.sum_comp bandPainting,Fintype.sum_prod_type]
  let X := fun f => (spotReading (outsideDots m) b f * edgeReading E b f) *
    ∏ i, localTrace b (f ∘ p i) (insideDots m i)
  trans (∑ f, X f)
  · apply Finset.sum_congr rfl
    intro f _
    exact bandGraph.factor b t E f m
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f _ d
  have e : ¬edgeLegal E f := mt legalPanel.mem.mpr d
  rw [edgeReading.illegal e,mul_zero,zero_mul]
end Frontier

end Xinghan.Plane
