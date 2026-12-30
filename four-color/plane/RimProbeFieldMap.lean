import RimProbeFieldEnds

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


variable {L : Type} [CommRing L]

lemma hueDelta.mapped (u : K →+* L) (z : Hue → K) :
    u (hueDelta z) = hueDelta (u ∘ z) := by
  simp only [hueDelta,hueDiff,Function.comp_apply,map_prod,map_sub]

lemma hueMinor.mapped (u : K →+* L) (z : Hue → K) (i : Hue) :
    u (hueMinor z i) = hueMinor (u ∘ z) i := by
  have w : u (if i.2 then -1 else 1) = if i.2 then -1 else 1 := by split <;> simp
  simp only [hueMinor,hueDiff,Function.comp_apply,map_prod,map_sub,map_mul,w]

variable [Fintype V]

theorem colourMoment.mapped (u : K →+* L) (E : Finset (V × V))
    (A : Finset (V → Hue)) (m : V → ℕ) (z : Hue → K) :
    u (colourMoment E A m z) = colourMoment E A m (u ∘ z) := by
  simp only [colourMoment,weightedPanel,siteWeight,pinWeight,edgeReading,
    map_sum,map_prod,map_sub,map_mul,map_pow,hueMinor.mapped,Function.comp_apply]

lemma hueDelta.regular [IsDomain K] (h : Injective z) : hueDelta z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨i,j⟩ t
  exact sub_ne_zero.mpr (h.ne (huePairs.ne t))
end Frontier

end Xinghan.Plane
