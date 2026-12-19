import Filtered

namespace Xinghan

/-- A cheap joint hitting set suffices for exact elimination. It need
not separate arbitrary patterns from one another. -/
theorem proxy (N : ℕ) (Z T : Finset ℕ) (hN : 0 < N)
    (hz : ∀ p ∈ Z, N-p ≠ 0) (ht : T ⊆ primePool N)
    (hprod : (∏ p ∈ T, p)^2 ≤ N)
    (hh : ∀ p ∈ Z, small N (N-p) ≠ ∅ → small N (N-p) ∩ T ≠ ∅) :
    ∃ w : ℕ →₀ ℚ, allowed N w ∧
      ∀ p ∈ Z, (∑ d ∈ (N-p).divisors, w d) =
        if small N (N-p) = ∅ then 1 else 0 := by
  let f := fun A : Finset ℕ => if A = ∅ then (0 : ℚ) else 1
  obtain ⟨c,hc⟩ := Conjectures.Goldbach.Hpi18vPatternDegree T T.powerset
    (by simp) (fun _ h => Finset.mem_powerset.mp h) f (by simp [f])
  have hpos : ∀ p ∈ T, 1 ≤ p := fun p h => (univ_mem.mp (ht h)).1.pos
  have hq : ∀ B ∈ queries T T.powerset.card, B.Nonempty ∧
      (∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N) ∧ (∏ p ∈ B, p)^2 ≤ N := by
    intro B hb
    obtain ⟨hs,hn,_⟩ := Finset.mem_filter.mp hb
    have hs' := Finset.mem_powerset.mp hs
    exact ⟨hn,fun _ hp => univ_mem.mp (ht (hs' hp)),(subsetCost hs' hpos).trans hprod⟩
  obtain ⟨w,h1,hw,he⟩ := realizeWeights N _ c hN hq
  refine ⟨w,⟨h1,hw⟩,fun p hp => ?_⟩
  let A := small N (N-p)
  have ha : A ∩ T ⊆ T := Finset.inter_subset_right
  have eq : (queries T T.powerset.card).filter (fun B => B ⊆ A) =
      queries (A ∩ T) T.powerset.card := by
    rw [← restrictQueries _ _ _ ha]
    ext B
    simp only [Finset.mem_filter,Finset.subset_inter_iff]
    exact ⟨fun h => ⟨h.1,h.2,Finset.mem_powerset.mp (Finset.mem_filter.mp h.1).1⟩,
      fun h => ⟨h.1,h.2.1⟩⟩
  have hv : f (A ∩ T) = ∑ B ∈ queries (A ∩ T) T.powerset.card, c B :=
    hc _ (Finset.mem_powerset.mpr ha)
  rw [he _ (hz p hp),eq,← hv]
  change 1 - f (A ∩ T) = if A = ∅ then 1 else 0
  by_cases h : A = ∅
  · simp [h,f]
  · have h' : A ∩ T ≠ ∅ := hh p hp h
    simp [h,h',f]

/-- Even on the entire Boolean cube, the exact cutoff is the price
of a single largest joint test, independent of the implementation. -/
theorem cubeBudget (I : Finset ℕ) (h : I.Nonempty) (hi : ∀ p ∈ I, 1 ≤ p) (N : ℕ) :
    separates I.powerset (gates I I.powerset.card N) ↔ (∏ p ∈ I, p)^2 ≤ N := by
  rw [fullCriterion]
  constructor
  · intro hs
    exact (Finset.mem_filter.mp (hs (Finset.mem_erase.mpr
      ⟨h.ne_empty,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩))).2
  intro hp B hb
  obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hb
  have hs' := Finset.mem_powerset.mp hs
  have hd : B.card ≤ Nat.log 2 I.powerset.card := by
    rw [Finset.card_powerset]
    exact (Finset.card_le_card hs').trans (Nat.le_log_of_pow_le (by decide) le_rfl)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨hs,Finset.nonempty_iff_ne_empty.mpr hne,hd⟩,(subsetCost hs' hi).trans hp⟩

end Xinghan
