import RimProbePipeGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

def restCap (G : Hypermap D) (f : D → ℤ) (U : Finset (Site G)) : ℤ :=
  ∑ x, if exiting G (fun i => i ∈ U) x then 1 - f x else 0

theorem UnitStream.reserve (h : G.PlainCubic) (p : UnitStream G f)
    (U : Finset (Site G)) :
    restCap G f U = unitBorder G U - wholeLoad (divergence G f) U := by
  rw [p.cross_sum h,unitBorder,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases k : exiting G (fun i => i ∈ U) x <;> simp [k]

theorem UnitStream.reserve_nn (p : UnitStream G f) (U : Finset (Site G)) :
    0 ≤ restCap G f U := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact sub_nonneg.mpr (p.le _)
  exact le_rfl

theorem UnitStream.reserve_zero (p : UnitStream G f) (U : Finset (Site G)) :
    restCap G f U = 0 ↔
      ∀ x, sourceAt G x ∈ U → targetAt G x ∉ U → f x = 1 := by
  have r (x : D) (_ : x ∈ Finset.univ) :
      0 ≤ if exiting G (fun i => i ∈ U) x then 1 - f x else 0 := by
    split
    · exact sub_nonneg.mpr (p.le _)
    exact le_rfl
  rw [restCap,Finset.sum_eq_zero_iff_of_nonneg r]
  constructor
  · intro v x a b
    have q := v x (Finset.mem_univ _)
    rw [ite_eq_left (show exiting G (fun i => i ∈ U) x from ⟨a,b⟩)] at q
    omega
  intro l x _
  split
  next m => exact sub_eq_zero.mpr (l _ m.1 m.2).symm
  rfl

end Frontier

end Xinghan.Plane
