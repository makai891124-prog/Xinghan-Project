import RimProbePipeEdge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

def unitAt (i j : Site G) : ℤ :=
  if i = j then 1 else 0

theorem sendOne.balance (h : G.Cubic) (f : D → ℤ) (e : D) (i : Site G) :
    divergence G (sendOne G f e) i =
      divergence G f i + unitAt (sourceAt G e) i - unitAt (targetAt G e) i := by
  rw [←cubic_sum h,←cubic_sum h]
  simp only [sendOne,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

lemma sendOne.off (h : G.Plain) (a : sourceAt G e ∈ U) (c : targetAt G e ∈ U)
    (f : D → ℤ) (d : D) (s : sourceAt G d ∉ U ∨ targetAt G d ∉ U) :
    sendOne G f e d = f d := by
  have n : d ≠ e := by rintro rfl;exact s.elim (· a) (· c)
  have t : d ≠ G.edge e := by
    intro w
    subst d
    rcases s with v|v
    · exact v c
    unfold targetAt at v
    rw [G.plain_eq h] at v
    exact v a
  simp [sendOne,n,t]

end Frontier

end Xinghan.Plane
