import RimProbePipeSlack

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

def unitBorder (G : Hypermap D) (U : Finset (Site G)) : ℤ :=
  ∑ x, if exiting G (fun i => i ∈ U) x then 1 else 0

def cutDefect (G : Hypermap D) (b : Site G → ℤ) (U : Finset (Site G)) : ℤ :=
  wholeLoad b U - unitBorder G U

lemma UnitStream.cross_sum (h : G.PlainCubic) (p : UnitStream G f)
    (U : Finset (Site G)) :
    wholeLoad (divergence G f) U = ∑ x, if exiting G (fun i => i ∈ U) x then f x else 0 := by
  refine Eq.trans ?_ (cut_formula h f p.anti (fun i => i ∈ U))
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases l : i ∈ U <;> simp [l]

theorem UnitStream.lower_cut (h : G.PlainCubic) (p : UnitStream G f)
    (b : Site G → ℤ) (U : Finset (Site G)) :
    cutDefect G b U ≤ missedDemand G b f := by
  have a : wholeLoad (divergence G f) U ≤ unitBorder G U := by
    rw [p.cross_sum h,unitBorder]
    refine Finset.sum_le_sum ?_
    intro x _
    by_cases k : exiting G (fun i => i ∈ U) x
    · simp only [ite_eq_left k]
      exact p.le x
    simp only [ite_eq_right k,le_refl]
  exact (sub_le_sub_left a _).trans (missedDemand.ge G f b U)

theorem bestDemand.upper_cut (h : G.PlainCubic) (p : bestDemand G b f) :
    ∃ U, missedDemand G b f = cutDefect G b U := by
  obtain ⟨U,a,s⟩ := reachesFrom.maximal G f b
  refine ⟨U,?_⟩
  rw [p.slack a s,cutDefect]
  congr 1
  rw [p.1.cross_sum h,unitBorder]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases k : exiting G (fun i => i ∈ U) x
  · rw [ite_eq_left k,ite_eq_left k]
    exact a.full h p.1 s k.1 k.2
  simp [k]

end Frontier

end Xinghan.Plane
