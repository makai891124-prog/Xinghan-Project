import RimProbeFoldCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

lemma hits.adjacent (d : noRunThree A) (e : ¬startsClean A)
    (o : countFront A 10 % 2 ≠ 0) (i : Time) : A i ↔ ¬A (i+1) := by
  have w := d.bound
  have l : (∑ _k : Time, (1:ℕ)) < (∑ j, (hits A j + hits A (j+1))) → False := by
    rw [Finset.sum_add_distrib,hits.sum,hits.shift]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  constructor
  · intro p q
    apply l
    exact Finset.sum_lt_sum (fun j _ => hits.low e j)
      ⟨i,Finset.mem_univ i,by simp [hits,p,q]⟩
  exact fun p => by_contra fun q => e ⟨_,p,by simpa using q⟩

def alternatesAll (A : Stamp) := ∀ i, A i ↔ ¬A (i+1)

lemma alternatesAll.step (e : alternatesAll A) (i : Time) : A (i+2) ↔ A i := by
  rw [←two_ticks,e i,e (i+1),not_not]
end Frontier

end Xinghan.Plane
