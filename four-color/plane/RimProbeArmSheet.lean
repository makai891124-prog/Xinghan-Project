import RimProbeArmChart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

variable [Fintype I]

theorem beltAssembly.sum (b : Hue ≃ K) (s : I → I) (onto : Surjective s) (d : ℕ) :
    fieldMoment (beltAssembly s) (legalPanel (beltAssembly s)) (sideMark d) b =
    ∑ f : Belt I → Hue, (b (f northPeg)^3 * b (f southPeg)^d) * ∏ i, pegTerm (b ∘ f) i := by
  unfold beltAssembly
  rw [bandGraph.total b (beltGate.apart s)]
  let X := fun f => (spotReading (pegMark d) b f * edgeReading (beltBase s) b f) *
    ∏ i, checkSide b (f ∘ beltGate s i)
  trans ∑ f ∈ legalPanel (beltBase s), X f
  · apply Finset.sum_congr rfl
    intro f hf
    unfold X
    refine congrArg (fun t => (spotReading (pegMark d) b f * edgeReading (beltBase s) b f) * t) ?_
    apply Finset.prod_congr rfl
    intro i _
    exact localTrace.side b _ (beltBase.fits s f hf i)
  trans ∑ f, X f
  · apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ h
    have e : ¬edgeLegal (beltBase s) f := mt legalPanel.mem.mpr h
    unfold X
    rw [edgeReading.illegal e,mul_zero,zero_mul]
  apply Finset.sum_congr rfl
  intro f _
  unfold X
  rw [mul_assoc,pegMark.spots,beltBase.joined b s onto]
end Frontier

end Xinghan.Plane
