import RimProbeWeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

def besideFive (R : V → V → Prop) (S : Finset V) (x : V) :=
  ∃ i ∈ degreeFive R S, R x i

def highFives (R : V → V → Prop) (S : Finset V) :=
  (degreeFive R S).filter fun x => ¬ besideFive R S x ∧ 60 ≤ neighbourSum R S x

def candidateFives (R : V → V → Prop) (S : Finset V) :=
  degreeFive R S \ highFives R S

theorem twelve_candidates (z : CriticalNet R S) :
    12 ≤ (candidateFives R S).card := by
  have sub : highFives R S ⊆ degreeFive R S := Finset.filter_subset _ _
  have ap : ApartWithin R (highFives R S) := fun _ e i t r =>
    (Finset.mem_filter.mp e).2.1 ⟨i,sub t,r⟩
  have m := weighted_bound z sub ap
  have b : (∑ _i ∈ highFives R S, 60) ≤ ∑ i ∈ highFives R S, neighbourSum R S i :=
    Finset.sum_le_sum (fun _ h => (Finset.mem_filter.mp h).2.2)
  rw [Finset.sum_const,smul_eq_mul] at b
  have d := Finset.card_sdiff_add_card_eq_card sub
  unfold candidateFives
  omega

lemma share_le (z : CriticalNet R S) (t : R x y) :
    shareAt (friends R S y).card ≤ neighbourSum R S x :=
  Finset.single_le_sum (f:=fun i => shareAt (friends R S i).card)
    (fun _ _ => Nat.zero_le _) (friend_mem.mpr ⟨(z.names _ _ t).2,t⟩)

lemma away_low (z : CriticalNet R S) (e : ¬ besideFive R S x) (r : R x y) :
    6 ≤ (friends R S y).card := by
  have b := (z.names _ _ r).2
  have q : (friends R S y).card ≠ 5 := fun d => e ⟨_,Finset.mem_filter.mpr ⟨b,d⟩,r⟩
  have l := at_least_five z b
  omega

variable [Fintype V]

lemma candidate_pos (z : MaximalNet R S) (m : x ∈ candidateFives R S)
    (e : ¬besideFive R S x) :
    0 < neighbourSum R S x ∧ neighbourSum R S x < 60 := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
  obtain ⟨i,t,r⟩ := z.five_exception a
  have d := away_low z.toCriticalNet e t
  have h : 0 < shareAt (friends R S i).card := by unfold shareAt;split_ifs <;> omega
  exact ⟨h.trans_le (share_le z.toCriticalNet t),
    lt_of_not_ge (fun p => b (Finset.mem_filter.mpr ⟨a,e,p⟩))⟩

end Frontier

end Xinghan.Plane
