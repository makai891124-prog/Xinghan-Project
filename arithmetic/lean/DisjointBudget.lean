import Mathlib

open Finset
namespace Xinghan.Dilate
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Keep only points that belong to a single selected translate. -/
def alone (H : Finset α) (A : α → Finset β) (h : α) :=
  A h \ (H.erase h).biUnion (fun j => A h ∩ A j)

theorem trim (H : Finset α) (A : α → Finset β) (B : Finset β)
    (T C : ℕ) (hc : 2*H.card*C ≤ T) (hb : ∀ h ∈ H, A h ⊆ B)
    (ht : ∀ h ∈ H, T ≤ (A h).card)
    (hu : ∀ h ∈ H, ∀ k ∈ H, h ≠ k → (A h ∩ A k).card ≤ C) :
    H.card * T ≤ 2 * B.card := by
  have h₁ : ∀ h ∈ H, T ≤ 2*(alone H A h).card := by
    intro h hh
    let U := (H.erase h).biUnion (fun j => A h ∩ A j)
    have u : U.card ≤ H.card*C := by
      apply card_biUnion_le.trans
      apply le_trans (b:=∑ _j ∈ H.erase h, C)
      · exact sum_le_sum fun j hj => hu h hh j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    have v : (A h).card ≤ (alone H A h).card + U.card := by
      refine (card_le_card (show A h ⊆ alone H A h ∪ U from ?_)).trans (card_union_le _ _)
      intro b hb
      by_cases e : b ∈ U
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hb,e⟩)
    rw [mul_assoc] at hc
    have := ht h hh
    omega
  have hd : (↑H : Set α).PairwiseDisjoint (alone H A) := by
    intro a ha b hb ne
    refine disjoint_left.mpr fun y hy hz => ?_
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne.symm,hb⟩,
      mem_inter.mpr ⟨(mem_sdiff.mp hy).1,(mem_sdiff.mp hz).1⟩⟩)
  have h₂ : H.biUnion (alone H A) ⊆ B := by
    intro z hz
    obtain ⟨h,hh,hz⟩ := mem_biUnion.mp hz
    exact hb h hh (mem_sdiff.mp hz).1
  have h₃ := card_le_card h₂
  rw [card_biUnion hd] at h₃
  have h₄ := sum_le_sum h₁
  rw [← mul_sum,sum_const,smul_eq_mul] at h₄
  exact h₄.trans (Nat.mul_le_mul_left _ h₃)

end Xinghan.Dilate
