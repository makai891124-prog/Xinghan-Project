import RimProbePipeResidual

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

theorem shortByOne.total (h : G.PlainCubic) (a : shortByOne G f b i j) :
    (∑ k, b k) = 0 := by
  simp only [a.eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,unitAt.sum,
    a.toUnitStream.total h,sub_self,add_zero]

theorem shortByOne.defect (h : G.PlainCubic) (a : shortByOne G f b i j)
    (U : Finset (Site G)) :
    cutDefect G b U =
      insideMark U i - insideMark U j - restCap G f U := by
  have e : wholeLoad b U = wholeLoad (divergence G f) U +
      (insideMark U i - insideMark U j) := by
    have k := wholeLoad.linear U (divergence G f) (unitAt i) (unitAt j) 1
    simp only [one_mul,wholeLoad.unit] at k
    exact (congrArg (fun z => wholeLoad z U) (funext a.eq)).trans k
  rw [cutDefect,e,a.toUnitStream.reserve h]
  ring

theorem shortByOne.upper (h : G.PlainCubic) (a : shortByOne G f b i j)
    (U : Finset (Site G)) : cutDefect G b U ≤ 1 := by
  rw [a.defect h]
  have p := insideMark.bounds U i
  have q := insideMark.bounds U j
  have r := a.toUnitStream.reserve_nn U
  omega

end Frontier

end Xinghan.Plane
