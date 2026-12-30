import RimProbeBoxEdges

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

def bandReading (b : Hue ≃ K) (w : Fin 5 → Hue) (a : InSpot → Hue) :=
  bandRow (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) (b (w 4)) (b (a none))
    (b (a (some 0))) (b (a (some 1))) (b (a (some 2))) (b (a (some 3))) (b (a (some 4)))

lemma ringProduct.total (b : Hue ≃ K) (w : Fin 5 → Hue) (a : InSpot → Hue) :
    (∏ j, ringProduct b w a j) = bandReading b w a := by
  rw [portProduct5]
  unfold ringProduct bandReading bandRow
  rw [show (0:Fin 5)+1 = 1 by decide,show (1:Fin 5)+1 = 2 by decide,
    show (2:Fin 5)+1 = 3 by decide,show (3:Fin 5)+1 = 4 by decide,show (4:Fin 5)+1 = 0 by decide]
  ac_rfl

theorem bandEdge.read [IsDomain K] (b : Hue ≃ K) (p : I → Fin 5 → V)
    (f : V → Hue) (a : I → InSpot → Hue) (i : I) :
    (∏ d : BandPort, let e := bandEdge p i d; b (joinBandCol f a e.1) - b (joinBandCol f a e.2)) =
      bandReading b (f ∘ p i) (a i) := by
  rw [Fintype.prod_prod_type,←ringProduct.total]
  apply Finset.prod_congr rfl
  intro j _
  exact bandEdge.product b p f a i j
end Frontier

end Xinghan.Plane
