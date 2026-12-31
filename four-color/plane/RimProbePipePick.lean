import RimProbePipeLoss

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

lemma bestDemand.no_sink (p : bestDemand G b f) (a : canSend G f U i j)
    (d : divergence G f i < b i) : divergence G f j ≤ b j := by
  by_contra q
  obtain ⟨g,r,_,m⟩ := a
  have l := p.2 g r
  have v : missedDemand G b g + 1 = missedDemand G b f := by
    rw [missedDemand,←unitAt.sum G i,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [m]
    unfold unitAt
    by_cases s : i = u
    · subst u
      by_cases h : j = i
      · subst j; omega
      simp only [ite_eq_right h]
      omega
    by_cases h : j = u
    · subst u
      simp only [ite_eq_right s]
      omega
    simp [s,h]
  omega

theorem bestDemand.inside (p : bestDemand G b f) (a : reachesFrom G f b U)
    (d : i ∈ U) : divergence G f i ≤ b i := by
  obtain ⟨j,r,s⟩ := a _ d
  exact p.no_sink s r

end Frontier

end Xinghan.Plane
