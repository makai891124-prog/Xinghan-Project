import RimProbePipeSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

def insideMark (U : Finset (Site G)) (i : Site G) : ℤ :=
  if i ∈ U then 1 else 0

omit [Fintype D] in
lemma insideMark.bounds (U : Finset (Site G)) (i : Site G) :
    0 ≤ insideMark U i ∧ insideMark U i ≤ 1 := by
  unfold insideMark
  split <;> omega

theorem wholeLoad.unit (U : Finset (Site G)) (i : Site G) :
    wholeLoad (unitAt i) U = insideMark U i := by
  unfold wholeLoad
  rw [←Finset.sum_filter]
  simp [unitAt,insideMark]

theorem wholeLoad.linear (U : Finset (Site G)) (b c d : Site G → ℤ) (t : ℤ) :
    wholeLoad (fun i => b i + t*(c i - d i)) U =
    wholeLoad b U + t*(wholeLoad c U - wholeLoad d U) := by
  simp only [wholeLoad,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v _
  by_cases k : v ∈ U <;> simp [k]

structure shortByOne (G : Hypermap D) (f : D → ℤ) (b : Site G → ℤ) (i j : Site G) : Prop
    extends UnitStream G f where
  eq : ∀ k, b k = divergence G f k + (unitAt i k - unitAt j k)

end Frontier

end Xinghan.Plane
