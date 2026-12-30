import RimProbeFieldSwatch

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

lemma sampleHue.different (z : Hue → K) (e : Hue × Hue) (y : e ∈ huePairs) :
    hueDiff (sampleHue K) e ≠ hueDiff (C ∘ z) e := by
  rintro d
  have h := congrArg (fun x : Polynomial K => x.coeff (swatch e.1)) d
  have n : e.1 ≠ e.2 := huePairs.ne y
  simp [hueDiff,coeff_sub,sampleHue.slot,n,coeff_C,swatch.positive] at h

omit [IsDomain K] in
lemma sampleHue.distinct (l : Injective z) (e w : Hue × Hue)
    (y : e ∈ huePairs) (u : w ∈ huePairs) (t : e ≠ w) :
    hueDiff (C ∘ z) w * hueDiff (sampleHue K) e ≠
      hueDiff (C ∘ z) e * hueDiff (sampleHue K) w := by
  intro h
  obtain ⟨v,r,a,b⟩ := huePairs.exclusive e w y u t
  have k := congrArg (fun p : Polynomial K => p.coeff (swatch v)) h
  have n : e.1 ≠ e.2 := huePairs.ne y
  have j : z w.1 - z w.2 ≠ 0 := sub_ne_zero.mpr (l.ne (huePairs.ne u))
  simp only [hueDiff,Function.comp_apply,←map_sub,coeff_C_mul,coeff_sub,sampleHue.slot] at k
  rcases r with rfl|rfl <;> simp [n,n.symm,a,b,j] at k
  exact j (sub_eq_zero.mpr (sub_eq_zero.mp k).symm)

theorem sampleHue.available (l : Injective z) :
    independentSlopes (C ∘ z) (sampleHue K) where
  different := sampleHue.different z
  distinct e h w t := sampleHue.distinct l e w h t
end Frontier

end Xinghan.Plane
