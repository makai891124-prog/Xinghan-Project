import RimProbeFieldFinite

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable [Fintype V]

def spotReading (m : V → ℕ) (z : Hue → K) (f : V → Hue) :=
  ∏ i, z (f i) ^ m i

def fieldMoment (E : Finset (V × V)) (A : Finset (V → Hue)) (m : V → ℕ) (z : Hue → K) :=
  ∑ f ∈ A, spotReading m z f * edgeReading E z f

lemma colourMoment.recover (b : Hue ≃ K) (E : Finset (V × V))
    (A : Finset (V → Hue)) (m : V → ℕ) :
    colourMoment E A m b = (hueMinor b q0) ^ Fintype.card V * fieldMoment E A m b := by
  unfold colourMoment weightedPanel fieldMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [←mul_assoc]
  unfold siteWeight spotReading pinWeight
  rw [Finset.prod_mul_distrib]
  have l : (∏ v, hueMinor b (f v)) = hueMinor b q0 ^ Fintype.card V := by
    calc
      _ = ∏ _i : V, hueMinor b q0 :=
        Finset.prod_congr rfl fun _ _ => hueMinor.constant b _
      _ = _ := by simp
  rw [l]

theorem SwapFamily.field_vanish (h : SwapFamily E A) (b : Hue ≃ K)
    (s : E.card + ∑ v, m v < 3 * Fintype.card V) : fieldMoment E A m b = 0 := by
  have l := h.vanish b.injective s
  rw [colourMoment.recover] at l
  exact (mul_eq_zero.mp l).resolve_left (pow_ne_zero _ (hueMinor.regular b q0))

theorem SwapFamily.field_seven (h : SwapFamily E A) (b : Hue ≃ K)
    (k : E.card + 8 = 3 * Fintype.card V) (d : (∑ v, m v) ≤ 7) :
    fieldMoment E A m b = 0 :=
  h.field_vanish b (by omega)
end Frontier

end Xinghan.Plane
