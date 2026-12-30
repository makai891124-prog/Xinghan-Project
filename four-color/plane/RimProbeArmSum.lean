import RimProbeArmJoin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

lemma huePower.one_l (b : Hue ≃ K) (a h : K) :
    (∑ i, (a+b i)*(a+b i)*(b i+h)) = 1 := by
  have := huePower.char b
  have u := huePower.translate b a (fun z => z^3 + z^2*(a+h))
  have w (i) : (a+b i)*(a+b i)*(b i+h) = (a+b i)^3+(a+b i)^2*(a+h) := by grind
  simp only [w]
  rw [u,Finset.sum_add_distrib,←Finset.sum_mul]
  change huePower b 3 + huePower b 2 * (a+h) = _
  rw [huePower.three,huePower.silent b 2 (by decide),zero_mul,add_zero]

omit [IsDomain K] in
lemma oneRow.fixes (b : Hue ≃ K) (a h x l : K) :
    (∑ i, oneRow a h x l (b i)) = (a+x)^3*(x+l)*(a+l)*(l+h)*(a+h) := by
  rw [Finset.sum_eq_single_of_mem (b.symm a) (Finset.mem_univ _)]
  · simp [oneRow]
  intro i _ t
  have k : b i ≠ a := fun w => t (b.injective (w.trans (b.apply_symm_apply a).symm))
  simp [oneRow,k]

theorem oneRow.sum (b : Hue ≃ K) (a h : K) :
    (∑ i, ∑ j, ∑ k, oneRow a h (b i) (b j) (b k)) = a+h := by
  simp only [oneRow.fixes]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul]
  simp only [huePower.one_x]
  rw [huePower.one_l,one_mul]
end Frontier

end Xinghan.Plane
