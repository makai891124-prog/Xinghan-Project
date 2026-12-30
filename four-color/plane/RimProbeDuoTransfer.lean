import RimProbeDuoBlock

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

lemma branchLoad.floor (z : CriticalNet R S) (w : A ⊆ S) :
    3 * (A.card:ℤ) ≤ branchLoad R S A := by
  have t : (∑ _i ∈ A, (3:ℤ)) ≤ branchLoad R S A := by
    apply Finset.sum_le_sum
    intro i e
    have k := at_least_five z (w e)
    omega
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using t

lemma branchLoad.at_one (z : CriticalNet R S) (w : A ⊆ S) (m : a ∈ A) :
    branchLoad R S A = (friends R S a).card - (2:ℤ) ∧ A = {a} ∨
    (friends R S a).card + (1:ℤ) ≤ branchLoad R S A ∧ 2 ≤ A.card := by
  by_cases e : A = {a}
  · exact .inl ⟨by simp [branchLoad,e],e⟩
  have k : 2 ≤ A.card := by
    by_contra! t
    exact e (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr m)
      (by rw [Finset.card_singleton];omega)).symm
  have b := branchLoad.floor z (show A.erase a ⊆ S from
    Finset.Subset.trans (Finset.erase_subset _ _) w)
  have c := Finset.card_erase_add_one m
  unfold branchLoad at b ⊢
  have y := Finset.add_sum_erase A (fun v => (friends R S v).card - (2:ℤ)) m
  exact .inr ⟨by omega,k⟩

structure StarTransfer (R : V → V → Prop) (S : Finset V) (a : V)
    (U W : Fin 5 → Finset V) : Prop where
  root : ∀ i, a ∈ U i
  first : ∀ i, U i ⊆ S
  last : ∀ i, W i ⊆ S
  equal : ∀ i, branchLoad R S (U i) = branchLoad R S (W i)
  touches : ∀ v, R a v → ∃ i, v ∈ W i
  separated : ∃ g : Fin 5 → V, Injective g ∧ ∀ i, R a (g i) ∧ g i ∈ W i
end Frontier

end Xinghan.Plane
