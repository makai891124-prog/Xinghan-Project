import RimProbeLowRing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

def singles (R : V → V → Prop) (S : Finset V) :=
  (degreeFive R S).filter fun i => ¬ besideFive R S i

def credit (R : V → V → Prop) (S : Finset V) (x : V) : ℕ :=
  if besideFive R S x then 60 else 60 - neighbourSum R S x

theorem credit_needed (z : CriticalNet R S) :
    720 ≤ ∑ x ∈ degreeFive R S, credit R S x := by
  have m : singles R S ⊆ degreeFive R S := Finset.filter_subset _ _
  have a : ApartWithin R (singles R S) := fun _ h i k e =>
    (Finset.mem_filter.mp h).2 ⟨i,m k,e⟩
  have w := weighted_bound z m a
  unfold singles at w
  rw [Finset.sum_filter] at w
  have h (i : V) (_ : i ∈ degreeFive R S) :
      60 ≤ credit R S i + if ¬besideFive R S i then neighbourSum R S i else 0 := by
    unfold credit
    split_ifs <;> omega
  have p := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at p
  omega

variable [Fintype V]

lemma no_adjacent_credit (z : MaximalNet R S) (a : x ∈ degreeFive R S)
    (off : ¬besideFive R S x) : credit R S x ≤ 40 := by
  obtain ⟨i,e,d⟩ := z.five_exception a
  have r := share_le z.toCriticalNet e
  have b := away_low z.toCriticalNet off e
  rw [credit,ite_eq_right off]
  unfold shareAt at r
  split_ifs at r <;> omega

theorem candidate_credit (z : MaximalNet R S) :
    720 ≤ ∑ x ∈ S.filter (onList R S), credit R S x := by
  have s : S.filter (onList R S) ⊆ degreeFive R S :=
    fun _ h => (Finset.mem_filter.mp h).2.1
  rw [Finset.sum_subset s]
  · exact credit_needed z.toCriticalNet
  intro i v n
  have k : i ∈ highFives R S := by
    by_contra m
    exact n (Finset.mem_filter.mpr ⟨degree_sub _ _ v,z.candidate (Finset.mem_sdiff.mpr ⟨v,m⟩)⟩)
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp k).2
  rw [credit,ite_eq_right a]
  omega

end Frontier

end Xinghan.Plane
