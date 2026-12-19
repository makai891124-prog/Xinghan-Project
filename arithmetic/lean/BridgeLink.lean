import BridgeGate
import BridgeNumbers
namespace Xinghan.Bridge
open Finset Nine
variable {ι : Type*}

theorem spare {T J : Finset ι} (hJ : J ⊆ T) (P S U : ι → ℝ)
    (L A e : ℝ)
    (h₁ : L ≤ A + ∑ i ∈ T, P i)
    (h₂ : ∑ i ∈ T, U i ≤ L+e)
    (h₃ : ∀ i ∈ T, P i ≤ S i)
    (h₄ : ∀ i ∈ T, S i ≤ U i) :
    (∑ i ∈ J, U i) ≤ (∑ i ∈ J, P i) + A + e ∧
    (∑ i ∈ J, (S i - P i)) ≤ A + e := by
  have h : ∑ i ∈ J, (U i - P i) ≤ A + e := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg hJ
      (fun i hi _ => sub_nonneg.mpr ((h₃ i hi).trans (h₄ i hi))))
    rw [sum_sub_distrib]
    linarith only [h₁,h₂]
  constructor
  · rw [sum_sub_distrib] at h
    linarith only [h]
  · refine le_trans (sum_le_sum fun i hi => ?_) h
    linarith only [h₄ i (hJ hi)]

def control (N j : ℕ) : Prop := pairTest N j ∨
  ∃ (S : Finset (Fin 5 → ℕ)) (m : (Fin 5 → ℕ) → ℝ),
    (∀ x ∈ S, 0 ≤ m x) ∧ (∀ x ∈ S, fits N x) ∧ (∑ x ∈ S, m x) = 1 ∧
    let z := miss N j S m id
    z 0 * AB ≤ available 0.2195 0.236 0.4329 + 0.01 * AB ∧
    z 1 * AB ≤ available 0.2195 0.236 0.4329 + 0.01 * AB ∧
    z 3 * AC ≤ available 0.200 0.208 0.4609 + 0.01 * AC ∧
    z 2 * BB ≤ available 0.2195 0.225 0.4439 + 0.01 * BB ∧
    z 4 + z 5 + z 6 + z 7 + z 8 ≤ 0.01

theorem cover {N j : ℕ} (h : control N j) : proofData N j := by
  rcases h with h|⟨S,m,hm,hf,hn,hh⟩
  · exact Or.inl h
  refine Or.inr ⟨S,m,hm,hf,?_⟩
  rw [hn]
  simp only [Fin.sum_univ_succ]
  norm_num
  have h' := combined hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
  linarith only [h']

theorem window (K : ℕ)
    (h : ∀ n : ℕ, K ≤ n → 4 ∣ n → LocalGRH n → control n 3) :
    ¬ Prepared :=
  frozen K fun m _ hk _ h4 _ hg _ => cover (h (2*m) hk h4 hg)
end Xinghan.Bridge
