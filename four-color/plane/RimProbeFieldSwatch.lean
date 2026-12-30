import RimProbeFieldSlopes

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

def swatch (i : Hue) : ℕ :=
  if i.1 then (if i.2 then 4 else 3) else (if i.2 then 2 else 1)

lemma swatch.positive (i : Hue) : swatch i ≠ 0 :=
  (by unfold swatch; decide : ∀ i, swatch i ≠ 0) i

lemma swatch.inj : Injective swatch := by
  intro i j
  exact (by unfold swatch; decide : ∀ i j : Hue, swatch i = swatch j → i = j) i j

def sampleHue (K : Type) [CommRing K] (i : Hue) : Polynomial K := Polynomial.X ^ swatch i

lemma sampleHue.inj (K : Type) [CommRing K] [IsDomain K] : Injective (sampleHue K) := by
  intro i j t
  apply swatch.inj
  simpa [sampleHue] using congrArg Polynomial.natDegree t

lemma sampleHue.slot (K : Type) [CommRing K] (i j : Hue) :
    (sampleHue K i).coeff (swatch j) = if j = i then 1 else 0 := by
  simp [sampleHue,coeff_X_pow,swatch.inj.eq_iff]

lemma huePairs.exclusive (e w : Hue × Hue) (h : e ∈ huePairs) (l : w ∈ huePairs) (t : e ≠ w) :
    ∃ k : Hue, (k = e.1 ∨ k = e.2) ∧ k ≠ w.1 ∧ k ≠ w.2 := by
  have r : w ≠ (e.2,e.1) := by
    rintro rfl
    exact (by decide : ∀ i j : Hue, (i,j) ∈ huePairs → (j,i) ∈ huePairs → False) _ _ h l
  by_cases a : e.1 ≠ w.1 ∧ e.1 ≠ w.2
  · exact ⟨_,.inl rfl,a⟩
  have u := huePairs.ne h
  have v := huePairs.ne l
  refine ⟨_,.inr rfl,?_⟩
  grind
end Frontier

end Xinghan.Plane
