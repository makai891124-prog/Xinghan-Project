import RimProbeFieldHits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


variable [Fintype V] {p : Fin 5 → V}

variable {L J : List (V × V)} {d : ℕ}

omit [IsDomain K] in
lemma fieldMoment.every (E : Finset (V × V)) (m : V → ℕ) (z : Hue → K) :
    fieldMoment E (legalPanel E) m z = ∑ f, spotReading m z f * edgeReading E z f := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro f u h
  have w : ¬edgeLegal E f := fun t => h (Finset.mem_filter.mpr ⟨u,t⟩)
  rw [edgeReading.illegal w,mul_zero]

lemma fieldMoment.nil (m : V → ℕ) (b : Hue ≃ K) :
    fieldMoment ∅ (legalPanel ∅) m b =
      if ∀ v, tripleHit (m v) then 1 else 0 := by
  rw [fieldMoment.every]
  simp only [edgeReading,Finset.prod_empty,mul_one,spotReading]
  rw [←Fintype.prod_sum (fun v c => b c ^ m v)]
  change (∏ v, huePower b (m v)) = _
  simp only [huePower.hit,Finset.prod_ite_zero]
  simp

theorem fieldMoment.insert {a : V × V} (u : a ∉ E) (m : V → ℕ) (b : Hue ≃ K) :
    fieldMoment (insert a E) (legalPanel (insert a E)) m b =
      fieldMoment E (legalPanel E) (moreDots m a.1) b +
      fieldMoment E (legalPanel E) (moreDots m a.2) b := by
  rw [fieldMoment.every,fieldMoment.every,fieldMoment.every,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [spotReading.add,spotReading.add]
  simp only [edgeReading,Finset.prod_insert u,huePower.minus b,←mul_assoc,mul_add,add_mul]
end Frontier

end Xinghan.Plane
