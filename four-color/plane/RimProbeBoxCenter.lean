import RimProbeBoxTrace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable [IsDomain K]

theorem bandTrace.silent (b : Hue ≃ K) (a c d e f : K) :
    (∑ i, bandTrace a c d e f (b i)) = 0 := by
  have := huePower.char b
  let X := bandLead a c d e f
  let Y := bandTrace a c d e f 1 + bandTrace a c d e f 0 + X
  let Z := bandTrace a c d e f 0
  have q (z : K) : bandTrace a c d e f z = X*z^2 + Y*z^1 + Z*z^0 := by
    rw [pow_one,pow_zero,mul_one]
    exact bandTrace.quadratic _ _ _ _ _ _
  simp only [q,Finset.sum_add_distrib,←Finset.mul_sum]
  change X*huePower b 2 + Y*huePower b 1 + Z*huePower b 0 = _
  rw [huePower.silent b _ (by decide),huePower.silent b _ (by decide),
    huePower.silent b _ (by decide)]
  simp

theorem bandTrace.one (b : Hue ≃ K) (a c d e f : K) :
    (∑ i, bandTrace a c d e f (b i) * b i) = bandLead a c d e f := by
  have := huePower.char b
  let X := bandLead a c d e f
  let Y := bandTrace a c d e f 1 + bandTrace a c d e f 0 + X
  let Z := bandTrace a c d e f 0
  have q (z : K) : bandTrace a c d e f z * z = X*z^3 + Y*z^2 + Z*z^1 := by
    rw [bandTrace.quadratic]
    unfold Y Z X
    ring
  simp only [q,Finset.sum_add_distrib,←Finset.mul_sum]
  change X*huePower b 3 + Y*huePower b 2 + Z*huePower b 1 = _
  rw [huePower.three,huePower.silent b _ (by decide),huePower.silent b _ (by decide)]
  simp [X]
end Frontier

end Xinghan.Plane
