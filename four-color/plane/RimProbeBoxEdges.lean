import RimProbeBoxInject

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

lemma portProduct4 (r : Fin 4 → K) :
    (∏ j, r j) = r 0 * r 1 * r 2 * r 3 := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
  simp [mul_assoc]

lemma portProduct5 (r : Fin 5 → K) :
    (∏ j, r j) = r 0 * r 1 * r 2 * r 3 * r 4 := by
  rw [show (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  simp [mul_assoc]

def joinBandCol (f : V → Hue) (a : I → InSpot → Hue) : Patched V I → Hue :=
  Sum.elim f (fun x => a x.1 x.2)

def ringProduct (b : Hue ≃ K) (w : Fin 5 → Hue) (a : InSpot → Hue) (j : Fin 5) :=
  spokeWeight (b (w j)) (b (w (j+1))) (b (a none)) (b (a (some j))) *
    (b (a (some j)) + b (a (some (j+1))))

lemma bandEdge.product [IsDomain K] (b : Hue ≃ K) (p : I → Fin 5 → V)
    (f : V → Hue) (a : I → InSpot → Hue) (i : I) (j : Fin 5) :
    (∏ k : Fin 4, let e := bandEdge p i (j,k); b (joinBandCol f a e.1) - b (joinBandCol f a e.2)) =
      ringProduct b (f ∘ p i) (a i) j := by
  rw [portProduct4]
  simp only [huePower.minus b]
  rfl
end Frontier

end Xinghan.Plane
