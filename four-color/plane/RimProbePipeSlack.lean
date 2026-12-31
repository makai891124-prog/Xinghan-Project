import RimProbePipePick

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

def wholeLoad (b : Site G → ℤ) (U : Finset (Site G)) : ℤ :=
  ∑ i, if i ∈ U then b i else 0

theorem bestDemand.slack (p : bestDemand G b f) (a : reachesFrom G f b U)
    (s : ∀ W, reachesFrom G f b W → W.card ≤ U.card) :
    missedDemand G b f = wholeLoad b U - wholeLoad (divergence G f) U := by
  unfold wholeLoad
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases d : i ∈ U
  · rw [ite_eq_left d,ite_eq_left d]
    have m := p.inside a d
    omega
  rw [ite_eq_right d,ite_eq_right d]
  have k : ¬divergence G f i < b i := fun t => d (a.source p.1 s t)
  omega

theorem missedDemand.ge (G : Hypermap D) (f : D → ℤ) (b : Site G → ℤ)
    (U : Finset (Site G)) :
    wholeLoad b U - wholeLoad (divergence G f) U ≤ missedDemand G b f := by
  unfold wholeLoad
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases d : i ∈ U <;> simp [d]

end Frontier

end Xinghan.Plane
