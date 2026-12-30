import RimProbeBoxOrder

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

variable [Fintype I]

theorem bandGraph.read [IsDomain K] (b : Hue ≃ K) (t : gateApart p)
    (E : Finset (V × V)) (f : V → Hue) (a : I → InSpot → Hue) :
    edgeReading (bandGraph E p) b (joinBandCol f a) =
      edgeReading E b f * ∏ i, bandReading b (f ∘ p i) (a i) := by
  unfold edgeReading bandGraph
  rw [Finset.prod_image (liftEdge.inj t E).injOn,Fintype.prod_sum_type,Fintype.prod_prod_type]
  congr 1
  · exact E.prod_attach (fun e => b (f e.1) - b (f e.2))
  apply Finset.prod_congr rfl
  intro i _
  exact bandEdge.read b p f a i

def outsideDots (m : Patched V I → ℕ) := fun v => m (.inl v)

def insideDots (m : Patched V I → ℕ) (i : I) := fun v => m (.inr (i,v))

theorem bandGraph.spots [Fintype V] (b : Hue ≃ K) (f : V → Hue)
    (a : I → InSpot → Hue) (m : Patched V I → ℕ) :
    spotReading m b (joinBandCol f a) =
      spotReading (outsideDots m) b f * ∏ i, spotReading (insideDots m i) b (a i) := by
  unfold spotReading
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl
end Frontier

end Xinghan.Plane
