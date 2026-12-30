import RimProbeLightPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable [Fintype V]

theorem MaximalNet.candidate (z : MaximalNet R S) (d : x ∈ candidateFives R S) :
    x ∈ degreeFive R S ∧ (besideFive R S x ∨ SmallRing R S x) := by
  have m := (Finset.mem_sdiff.mp d).1
  refine ⟨m,or_iff_not_imp_left.mpr ?_⟩
  intro n
  have t := z.toCriticalNet
  have b := (candidate_pos z d n).2
  refine ⟨?_,?_,?_,?_⟩
  · intro i e
    have r := share_le t e
    refine ⟨away_low t n e,?_⟩
    unfold shareAt at r
    split_ifs at r <;> omega
  · obtain ⟨j,e,r⟩ := z.five_exception m
    have a := (z.names _ _ e).2
    have c := away_low t n e
    exact ⟨j,friend_mem.mpr ⟨Finset.mem_filter.mpr ⟨a,by omega⟩,e⟩⟩
  · have l := upper_mass R S x
    omega
  intro i u j v e
  obtain ⟨a,r⟩ := friend_mem.mp u
  obtain ⟨c,s⟩ := friend_mem.mp v
  exact sum_tiny (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp c).2
    (lt_of_le_of_lt (deg_mass t r s e) b)

def onList (R : V → V → Prop) (S : Finset V) (x : V) :=
  x ∈ degreeFive R S ∧ (besideFive R S x ∨ SmallRing R S x)

theorem MaximalNet.twelve (z : MaximalNet R S) :
    12 ≤ (S.filter (onList R S)).card := by
  apply (twelve_candidates z.toCriticalNet).trans
  apply Finset.card_le_card
  intro i k
  exact Finset.mem_filter.mpr ⟨degree_sub _ _ (z.candidate k).1,z.candidate k⟩

/-- The restricted goal still needs both the adjacent-five and isolated-five cases. -/
theorem local_suffices
    (solve : ∀ (R : V → V → Prop) (S : Finset V), MaximalNet R S →
      (12 ≤ (S.filter (onList R S)).card) → False)
    (h : Neighbours R) (p : Drawn R) (e : CoversNames R S) : CanUse R Quad := by
  by_contra n
  obtain ⟨Q,K,z⟩ := descend_net h p e n
  obtain ⟨L,k⟩ := maximal_net z
  exact solve L K k k.twelve

end Frontier

end Xinghan.Plane
