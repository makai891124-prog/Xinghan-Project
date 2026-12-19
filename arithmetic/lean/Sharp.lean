import LocalGlobal

namespace Xinghan

/-- Sharpness. All r-subsets on r+b positions are indispensable. -/
theorem allIndispensable (r b : ℕ) (I : Finset ℕ) (hI : I.card = r+b)
    (G : Finset (Finset ℕ)) (hs : G ⊆ I.powersetCard r)
    (he : ∀ X : Finset ℕ, X.card ≤ b → (hit (I.powersetCard r) X ↔ hit G X)) :
    G = I.powersetCard r := by
  apply Finset.Subset.antisymm hs
  intro W hW
  obtain ⟨hw,hc⟩ := Finset.mem_powersetCard.mp hW
  let X := I \ W
  have hX : X.card ≤ b := by
    unfold X
    rw [Finset.card_sdiff_of_subset hw, hc, hI]
    omega
  by_contra hn
  have hg : hit G X := by
    intro V hV
    obtain ⟨hv,hcr⟩ := Finset.mem_powersetCard.mp (hs hV)
    by_contra h
    have hsub : V ⊆ W := by
      intro a ha
      by_contra hna
      exact h ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨hv ha,hna⟩⟩⟩
    have eq := Finset.eq_of_subset_of_card_le hsub (by omega : W.card ≤ V.card)
    exact hn (eq ▸ hV)
  obtain ⟨x,hx⟩ := (he X hX).mpr hg W hW
  have ht := Finset.mem_inter.mp hx
  exact (Finset.mem_sdiff.mp ht.2).2 ht.1

theorem exactWorstCase (r b : ℕ) :
    let bound := Nat.choose (r+b) r
    (∀ F : Finset (Finset ℕ), (∀ W ∈ F, W.card ≤ r) →
      ∃ G : Finset (Finset ℕ), G ⊆ F ∧ G.card ≤ bound ∧
        ∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit G X)) ∧
    (∃ F : Finset (Finset ℕ), (∀ W ∈ F, W.card ≤ r) ∧
      ∀ G : Finset (Finset ℕ), G ⊆ F →
        (∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit G X)) → bound ≤ G.card) := by
  intro bound
  constructor
  · intro F hf
    exact Conjectures.Goldbach.Hpk18vSmallWitness F r b hf
  · let I := Finset.range (r+b)
    have hi : I.card = r+b := Finset.card_range _
    refine ⟨I.powersetCard r, fun W hw => (Finset.mem_powersetCard.mp hw).2.le, ?_⟩
    intro G hs he
    rw [allIndispensable r b I hi G hs he, Finset.card_powersetCard, hi]

/-- Independent unit price per query, per input occurrence, and per reused channel. -/
theorem simultaneousMinimum (I : Finset ℕ) :
    ∃ Q : Finset (Finset ℕ), separates I.powerset Q ∧
      Q.card = 2^I.card - 1 ∧
      (∑ B ∈ Q, B.card) = I.card * 2^(I.card-1) ∧ (Q.biUnion id).card = I.card ∧
      ∀ R, separates I.powerset R →
        Q.card ≤ R.card ∧ (∑ B ∈ Q, B.card) ≤ ∑ B ∈ R, B.card ∧
        (Q.biUnion id).card ≤ (R.biUnion id).card := by
  refine ⟨I.powerset.erase ∅, (fullCriterion I _).mpr (Finset.Subset.refl _),
    queryCount I, expense I, congrArg Finset.card (reuse I), ?_⟩
  intro R hr
  rw [queryCount, expense, reuse]
  obtain ⟨h1,h2,h3⟩ := fullCosts I R hr
  exact ⟨h1,h2,Finset.card_le_card h3⟩

end Xinghan
