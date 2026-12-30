import RimProbeFieldBounds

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

def splitLines (H : Hue → Polynomial K) :=
  (∀ i, (H i).natDegree ≤ 1) ∧
  (∀ e ∈ huePairs, (hueDiff H e).natDegree = 1) ∧
  ∀ e ∈ huePairs, ∀ t ∈ huePairs, e ≠ t → apartOver (hueDiff H e) (hueDiff H t)

lemma splitLines.degree (s : splitLines H) (n : ℕ) :
    hueDelta H ^ n ≠ 0 ∧ (hueDelta H ^ n).natDegree = n*6 := by
  obtain ⟨j,k⟩ := poly_product_linear s.2.1
  refine ⟨pow_ne_zero _ j,?_⟩
  unfold hueDelta
  rw [natDegree_pow,k,huePairs.size]

variable [Fintype V]

theorem SwapFamily.many (h : SwapFamily E A) (s : splitLines H) (m : V → ℕ) :
    dividesOver (hueDelta H ^ Fintype.card V) (colourMoment E A m H) := by
  unfold hueDelta
  rw [←Finset.prod_pow]
  apply dividesOver.product
  · intro e l
    exact ⟨1,one_ne_zero,by simpa using h.pair_power m H e l⟩
  intro e l t u v
  exact (s.2.2 _ l _ u v).power _

theorem SwapFamily.short (h : SwapFamily E A) (s : splitLines H) {m : V → ℕ}
    (k : E.card + ∑ i, m i < 3 * Fintype.card V) :
    colourMoment E A m H = 0 := by
  by_contra y
  have t := ((h.many s m).bound y).trans (colourMoment.bound s.1 _ _ _)
  rw [(s.degree _).2] at t
  omega
end Frontier

end Xinghan.Plane
