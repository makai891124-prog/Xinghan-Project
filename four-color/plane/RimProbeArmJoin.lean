import RimProbeArmCell

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K] {r s t u v x y z : K}

theorem rowIn.join (b : Hue ≃ K) (a h x l r : K) :
    rowIn a h x l r * rowOut a x l = oneRow a h x l r := by
  unfold rowIn rowOut oneRow
  split
  next e =>
    rcases huePower.reduce b a x l with v|v
    · calc
        _ = (a+x)*(x+l)*(l+a)*(a+x)^3*(a+l) * ((x+l)*(l+h)*(a+h)) := by ring
        _ = _ := by rw [v];ring
    subst l
    simp [huePower.plus b]
  simp

omit [IsDomain K] in
lemma huePower.translate (b : Hue ≃ K) (a : K) (f : K → K) :
    (∑ i, f (a+b i)) = ∑ i, f (b i) := by
  let d := fun i => b.symm (a+b i)
  have g : Injective d := fun _ _ h =>
    b.injective (add_left_cancel (b.symm.injective h))
  apply Fintype.sum_bijective d (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨g,rfl⟩)
  intro i
  simp [d]

lemma huePower.one_x (b : Hue ≃ K) (a l : K) :
    (∑ i, (a+b i)^3*(b i+l)) = a+l := by
  have := huePower.char b
  have u := huePower.translate b a (fun z => z^4 + z^3 * (a+l))
  have w (i) : (a+b i)^3*(b i+l) = (a+b i)^4 + (a+b i)^3*(a+l) := by grind
  simp only [w]
  rw [u,Finset.sum_add_distrib,←Finset.sum_mul]
  change huePower b 4 + huePower b 3 * (a+l) = _
  rw [huePower.silent4,huePower.three,one_mul,zero_add]
end Frontier

end Xinghan.Plane
