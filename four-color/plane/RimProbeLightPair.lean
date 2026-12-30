import RimProbeLightSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

lemma deg_mass (z : CriticalNet R S) (a : R x v) (b : R x w) (d : v ≠ w) :
    shareAt (friends R S v).card + shareAt (friends R S w).card ≤ neighbourSum R S x := by
  have t : ({v,w} : Finset V) ⊆ friends R S x :=
    Finset.insert_subset (friend_mem.mpr ⟨(z.names _ _ a).2,a⟩)
      (Finset.singleton_subset_iff.mpr (friend_mem.mpr ⟨(z.names _ _ b).2,b⟩))
  have m := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i => shareAt (friends R S i).card) t (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair d] at m
  exact m

lemma upper_mass (R : V → V → Prop) (S : Finset V) (x : V) :
    20 * (friends R (largeSites R S) x).card ≤ neighbourSum R S x := by
  let A := friends R (largeSites R S) x
  have s : A ⊆ friends R S x := friends_subset R (Finset.filter_subset _ _) _
  have m : (∑ _i ∈ A, 20) ≤ ∑ i ∈ A, shareAt (friends R S i).card := by
    apply Finset.sum_le_sum
    intro i h
    have z : 7 ≤ (friends R S i).card := (Finset.mem_filter.mp (friend_mem.mp h).1).2
    unfold shareAt
    split_ifs <;> omega
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at m
  exact m.trans (Finset.sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => Nat.zero_le _))

def lowPair (a b : ℕ) : Prop := (a = 7 ∧ b ≤ 8) ∨ (b = 7 ∧ a ≤ 8)

lemma sum_tiny {a b : ℕ} (x : 7 ≤ a) (y : 7 ≤ b) (s : shareAt a + shareAt b < 60) :
    lowPair a b := by
  unfold shareAt at s
  unfold lowPair
  split_ifs at s <;> omega

structure SmallRing (R : V → V → Prop) (S : Finset V) (x : V) : Prop where
  range : ∀ i, R x i → 6 ≤ (friends R S i).card ∧ (friends R S i).card ≤ 10
  someHigh : (friends R (largeSites R S) x).Nonempty
  fewHigh : (friends R (largeSites R S) x).card ≤ 2
  pairs : ∀ i ∈ friends R (largeSites R S) x, ∀ j ∈ friends R (largeSites R S) x,
    i ≠ j → lowPair (friends R S i).card (friends R S j).card

end Frontier

end Xinghan.Plane
