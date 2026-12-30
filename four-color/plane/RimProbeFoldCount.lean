import RimProbeFoldPick

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

def hits (A : Stamp) (i : Time) : ℕ := if A i then 1 else 0

lemma hits.sum (A : Stamp) : ∑ i, hits A i = countFront A 10 := by
  unfold countFront
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i _ => Finset.mem_range.mpr i.isLt
  · exact fun _ _ _ _ d => Fin.ext d
  · intro k l
    exact ⟨⟨k,Finset.mem_range.mp l⟩,Finset.mem_univ _,rfl⟩
  intro i _
  rw [loopTick.val]
  rfl

lemma hits.shift (A : Stamp) (k : Time) :
    (∑ i, hits A (i+k)) = countFront A 10 :=
  Eq.trans (Fintype.sum_equiv (Equiv.addRight k) _ (hits A) (fun _ => rfl)) (hits.sum A)

lemma noRunThree.bound (d : noRunThree A) : countFront A 10 ≤ 6 := by
  have m : (∑ i, (hits A i + hits A (i+1) + hits A (i+2))) ≤ ∑ _i : Time, 2 := by
    apply Finset.sum_le_sum
    intro i _
    have w := d i
    unfold hits
    split_ifs with l r u <;> first | decide | exact (w l r u).elim
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hits.sum,hits.shift,hits.shift] at m
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at m
  omega

lemma hits.low (e : ¬startsClean A) (i : Time) : 1 ≤ hits A i + hits A (i+1) := by
  by_cases d : A i
  · simp [hits,d]
  have f : A (i+1) := by_contra fun r => e ⟨_,r,by simpa using d⟩
  simp [hits,f]
end Frontier

end Xinghan.Plane
