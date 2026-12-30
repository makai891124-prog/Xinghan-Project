import RimProbeFieldSeparate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


variable {I : Type} {F : I → Polynomial K} {D : Finset I} {n : ℕ}
variable {H : Hue → Polynomial K}

variable [Fintype V] {m : V → ℕ}

theorem independentSlopes.vanish {y : Hue → K} (t : independentSlopes z y)
    (h : SwapFamily E A) (k : E.card + ∑ v, m v < 3 * Fintype.card V) :
    colourMoment E A m z = 0 := by
  have a := congrArg (evalRingHom (0 : K)) (h.short (fromTo.lines t) k)
  rw [colourMoment.mapped,fromTo.left,map_zero] at a
  exact a

theorem independentSlopes.compare {y : Hue → K} (t : independentSlopes z y)
    (h : SwapFamily E A) (k : E.card + ∑ v, m v ≤ 3 * Fintype.card V) :
    colourMoment E A m z * hueDelta y ^ Fintype.card V =
    colourMoment E A m y * hueDelta z ^ Fintype.card V := by
  have a := h.endpoints (fromTo.lines t) k 0 1
  change (evalRingHom (0 : K)) (colourMoment E A m (fromTo z y)) *
      (evalRingHom (1 : K)) (hueDelta (fromTo z y) ^ Fintype.card V) =
    (evalRingHom (1 : K)) (colourMoment E A m (fromTo z y)) *
      (evalRingHom (0 : K)) (hueDelta (fromTo z y) ^ Fintype.card V) at a
  simpa only [colourMoment.mapped,map_pow,hueDelta.mapped,fromTo.left,fromTo.right] using a

theorem SwapFamily.vanish (h : SwapFamily E A) (l : Injective z)
    (k : E.card + ∑ v, m v < 3 * Fintype.card V) :
    colourMoment E A m z = 0 := by
  apply (C_injective (R:=K))
  rw [map_zero,colourMoment.mapped]
  exact (sampleHue.available l).vanish h k
end Frontier

end Xinghan.Plane
