import RimProbeBoxLimit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

lemma huePower.add_ne (b : Hue ≃ K) : x + y ≠ 0 ↔ x ≠ y := by
  rw [←huePower.minus b,sub_ne_zero]

lemma huePower.third (b : Hue ≃ K) (p : x ≠ 0) (q : y ≠ 0) (t : x ≠ y) :
    x^2+x*y+y^2 = 0 := by
  have u := huePower.cube b p
  have v := huePower.cube b q
  have := huePower.char b
  apply mul_left_cancel₀ ((huePower.add_ne b).mpr t)
  rw [mul_zero]
  grind

lemma huePower.triangle (b : Hue ≃ K) (p : x ≠ 0) (q : y ≠ 0) (t : x ≠ y) :
    x*y*(x+y) = 1 := by
  have a := huePower.cube b ((huePower.add_ne b).mpr t)
  have u := huePower.cube b p
  have v := huePower.cube b q
  have := huePower.char b
  grind

lemma huePower.four_terms (b : Hue ≃ K) :
    ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
      ∀ f : K → K, (∑ i, f (b i)) = f 0 + f x + f y + f (x+y) := by
  let x := b q0 + b q1
  let y := b q0 + b q2
  have l : x ≠ 0 := (huePower.add_ne b).mpr (b.injective.ne (by decide))
  have t : y ≠ 0 := (huePower.add_ne b).mpr (b.injective.ne (by decide))
  have g : x ≠ y := fun u => (by decide : q1 ≠ q2) (b.injective (add_left_cancel u))
  have d := (huePower.add_ne b).mpr g
  have r : x ≠ x+y := fun h => t (add_left_cancel (h.symm.trans (add_zero _).symm))
  have w : y ≠ x+y := fun h => l (add_right_cancel (h.symm.trans (zero_add _).symm))
  let _ : Fintype K := Fintype.ofEquiv _ b
  have e : (Finset.univ : Finset K) = {0,x,y,x+y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Fintype.card_congr b,hueSize]
    simp [l.symm,t.symm,d.symm,r,w,g]
  refine ⟨x,y,l,t,g,?_⟩
  intro f
  rw [Equiv.sum_comp b f,e]
  simp [l.symm,t.symm,d.symm,g,r,w,add_assoc]
end Frontier

end Xinghan.Plane
