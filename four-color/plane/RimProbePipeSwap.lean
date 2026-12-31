import RimProbePipeExchange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {u v : Site G}

lemma restCap.edge_le (a : UnitStream G f) (p : sourceAt G e ∈ U)
    (q : targetAt G e ∉ U) :
    1 - f e ≤ restCap G f U := by
  let w (x : D) : ℤ := if exiting G (fun i => i ∈ U) x then 1 - f x else 0
  have h (x : D) (_ : x ∈ Finset.univ) : 0 ≤ w x := by
    unfold w
    split
    · exact sub_nonneg.mpr (a.le _)
    exact le_rfl
  have r : w e = 1 - f e := ite_eq_left ⟨p,q⟩
  exact r.ge.trans (Finset.single_le_sum h (Finset.mem_univ _))

theorem restCap.single (a : UnitStream G f) (p : sourceAt G e ∈ U)
    (q : targetAt G e ∉ U) (k : restCap G f U = 1 - f e)
    (d : D) (b : sourceAt G d ∈ U) (c : targetAt G d ∉ U) (l : d ≠ e) :
    f d = 1 := by
  let w (x : D) : ℤ := if exiting G (fun i => i ∈ U) x then 1 - f x else 0
  have h (x : D) (_ : x ∈ Finset.univ) : 0 ≤ w x := by
    unfold w
    split
    · exact sub_nonneg.mpr (a.le _)
    exact le_rfl
  have m : w d = 1 - f d := ite_eq_left ⟨b,c⟩
  have r : w e = 1 - f e := ite_eq_left ⟨p,q⟩
  have s := Finset.sum_le_sum_of_subset_of_nonneg (show ({d,e} : Finset D) ⊆ Finset.univ from
    Finset.subset_univ _) (f:=w) (fun x u _ => h x u)
  rw [Finset.sum_pair l,r,m] at s
  change 1 - f d + (1 - f e) ≤ restCap G f U at s
  have u := a.le d
  omega

end Frontier

end Xinghan.Plane
