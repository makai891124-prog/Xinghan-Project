import RimProbeFieldEight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

def smallPalette (b : Hue ≃ K) (i : Hue) :=
  ∏ j ∈ Finset.univ.erase i, (b i - b j)

omit [IsDomain K] in
lemma smallPalette.push (b : Hue ≃ K) (i : Hue) :
    (Finset.univ.erase i).image (fun j => b i - b j) =
    (Finset.univ.image b).erase 0 := by
  ext d
  rw [Finset.mem_erase,Finset.mem_image]
  constructor
  · rintro ⟨j,t,rfl⟩
    exact ⟨sub_ne_zero.mpr (b.injective.ne (Finset.mem_erase.mp t).1.symm),
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,b.apply_symm_apply _⟩⟩
  intro w
  refine ⟨b.symm (b i - d),Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,?_⟩
  · intro h
    have p := b.apply_symm_apply (b i - d)
    rw [h] at p
    exact w.1 (sub_eq_self.mp p.symm)
  rw [b.apply_symm_apply,sub_sub_cancel]

omit [IsDomain K] in
lemma smallPalette.same (b : Hue ≃ K) (i : Hue) :
    smallPalette b i = ∏ d ∈ (Finset.univ.image b).erase 0, d := by
  rw [←smallPalette.push b i,Finset.prod_image]
  · rfl
  intro a _ d _ e
  exact b.injective (sub_right_inj.mp e)

lemma smallPalette.nonzero (b : Hue ≃ K) (i : Hue) : smallPalette b i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ t =>
    sub_ne_zero.mpr (b.injective.ne (Finset.mem_erase.mp t).1.symm)

lemma hueMinor.constant (b : Hue ≃ K) (i : Hue) : hueMinor b i = hueMinor b q0 := by
  apply mul_right_cancel₀ (smallPalette.nonzero b i)
  have e : smallPalette b i = smallPalette b q0 :=
    (smallPalette.same b i).trans (smallPalette.same b q0).symm
  exact (hueMinor.denominator b i).trans (by rw [e];exact (hueMinor.denominator b q0).symm)

lemma hueMinor.regular (b : Hue ≃ K) (i : Hue) : hueMinor b i ≠ 0 := by
  intro v
  have t := hueMinor.denominator b i
  rw [v,zero_mul] at t
  exact hueDelta.regular b.injective t.symm
end Frontier

end Xinghan.Plane
