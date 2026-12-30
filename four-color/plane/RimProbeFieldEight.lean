import RimProbeFieldCancel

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

theorem SwapFamily.same_weight (h : SwapFamily E A) (l : Injective z)
    {y : Hue → K} (u : Injective y) (k : E.card + ∑ v, m v ≤ 3 * Fintype.card V) :
    colourMoment E A m z * hueDelta y ^ Fintype.card V =
    colourMoment E A m y * hueDelta z ^ Fintype.card V := by
  have w := (sampleHue.available l).compare h k
  have e := (sampleHue.available u).compare h k
  apply (C_injective (R:=K))
  simp only [map_mul,colourMoment.mapped,map_pow,hueDelta.mapped]
  have a := hueDelta.regular (sampleHue.inj K)
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card V) a)
  rw [mul_right_comm _ _ (hueDelta (sampleHue K) ^ Fintype.card V),w,
      mul_right_comm (colourMoment E A m (C ∘ y)) _ (hueDelta (sampleHue K) ^ Fintype.card V),e]
  exact mul_right_comm _ _ _

theorem SwapFamily.below_eight (h : SwapFamily E A) (l : Injective z)
    (b : E.card + 8 = 3 * Fintype.card V) (v : ∑ i, m i < 8) :
    colourMoment E A m z = 0 :=
  h.vanish l (by omega)

theorem SwapFamily.at_eight (h : SwapFamily E A) (l : Injective z)
    {y : Hue → K} (u : Injective y) (b : E.card + 8 = 3 * Fintype.card V) (v : ∑ i, m i = 8) :
    colourMoment E A m z * hueDelta y ^ Fintype.card V =
    colourMoment E A m y * hueDelta z ^ Fintype.card V :=
  h.same_weight l u (by omega)
end Frontier

end Xinghan.Plane
