import Mathlib

open Finset
namespace Xinghan.SmallDesign

set_option maxHeartbeats 1600000
variable {ι α : Type} [DecidableEq α]

theorem slack (k b : ℕ) (h : k + b ≤ 8) : (b-1)*(k-4) ≤ 2 := by
  have : k ≤ 8 := by omega
  interval_cases k <;> simp <;> omega

theorem total (s : Finset ι) (t : ι → Finset α) (d : ℕ)
    (h : ∀ i ∈ s, (t i).card ≤ d) :
    (s.biUnion t).card ≤ s.card * d := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := s) (g := fun _ => d) h

/-- The multi-axis row reduction. E is the pool of legal pairs on the minimal
transversal, A i is the part of E seen at row i. -/
theorem design (s : Finset ι) (E : Finset α) (A : ι → Finset α) (m : ι → ℕ) (k : ℕ)
    (hs : k + s.card ≤ 8)
    (sizes : ∀ i ∈ s, 2 ≤ m i ∧ m i ≤ k)
    (inside : ∀ i ∈ s, A i ⊆ E)
    (small : ∀ i ∈ s, m i = 2 → (A i).card ≤ 1)
    (full : ∀ i ∈ s, m i = k → A i = E)
    (enough : ∀ i ∈ s, m i - 3 ≤ (A i).card)
    (star : (∃ i ∈ s, m i = k) → ∃ G ⊆ E, G.card = k-3 ∧
       ∀ j ∈ s, (G ∩ A j).card ≤ m j-1) :
    ∃ G ⊆ E, ∀ i ∈ s, m i - 3 ≤ (G ∩ A i).card ∧ (G ∩ A i).card ≤ m i-1 := by
  classical
  let t := s.filter fun i => m i < k
  have ht := filter_subset (fun i => m i < k) s
  have sub : ∀ i, ∃ U ⊆ A i, i ∈ t → U.card = m i - 3 := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨V,hv,hc⟩ := exists_subset_card_eq (enough i (ht hi))
      exact ⟨V,hv,fun _ => hc⟩
    exact ⟨∅,empty_subset _,fun h => (hi h).elim⟩
  choose U hu hc using sub
  let G := t.biUnion U
  have ge : G ⊆ E := by
    intro a ha
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp ha
    exact inside i (ht hi) (hu i hi')
  have lo : ∀ i ∈ t, m i - 3 ≤ (G ∩ A i).card := by
    intro i hi
    rw [← hc i hi]
    exact card_le_card fun a ha => mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,ha⟩,hu i ha⟩
  have ub : ∀ i ∈ t, (U i).card ≤ k-4 := by
    intro i hi
    have := (mem_filter.mp hi).2
    rw [hc i hi]
    omega
  by_cases hex : ∃ i ∈ s, m i = k
  · by_cases big : ∃ j ∈ t, 4 ≤ m j
    · obtain ⟨i,hi,hk⟩ := hex
      obtain ⟨j,hj,h4⟩ := big
      have p := (mem_filter.mp hj).2
      have hji : j ≠ i := by intro e; subst j; omega
      have hsz : 1 < s.card := one_lt_card.mpr ⟨j,ht hj,i,hi,hji⟩
      have hsub : t ⊆ s.erase i := by
        intro a ha
        exact mem_erase.mpr ⟨by intro e; subst a; have := (mem_filter.mp ha).2; omega,ht ha⟩
      have g2 : G.card ≤ 2 := by
        apply (total t U _ ub).trans
        apply le_trans _ (slack k s.card hs)
        exact Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_erase_of_mem hi).le)
      have ek := enough i hi
      rw [hk,full i hi hk] at ek
      obtain ⟨V,hv,hve,hvc⟩ := exists_subsuperset_card_eq ge (show G.card ≤ k-3 by omega) ek
      refine ⟨V,hve,fun a ha => ?_⟩
      have ma := sizes a ha
      constructor
      · by_cases f : m a = k
        · rw [full a ha f,inter_eq_left.mpr hve,hvc,f]
        · exact (lo a (mem_filter.mpr ⟨ha,by omega⟩)).trans
            (card_le_card (inter_subset_inter_right hv))
      · have bound := card_le_card (inter_subset_left (s₁ := V) (s₂ := A a))
        by_cases h2 : m a = 2
        · simpa [h2] using (card_le_card (inter_subset_right (s₁ := V) (s₂ := A a))).trans
            (small a ha h2)
        by_cases h3 : m a = 3
        · have ai : a ≠ i := by intro e; subst a; omega
          have aj : a ≠ j := by intro e; subst a; omega
          have s3 : 3 ≤ s.card := by
            have q : 1 < (s.erase i).card := one_lt_card.mpr
              ⟨a,mem_erase.mpr ⟨ai,ha⟩,j,mem_erase.mpr ⟨hji,ht hj⟩,aj⟩
            rw [card_erase_of_mem hi] at q
            omega
          omega
        omega
    · obtain ⟨V,ve,vc,vh⟩ := star hex
      refine ⟨V,ve,fun i hi => ⟨?_,vh i hi⟩⟩
      by_cases h : m i = k
      · rw [full i hi h,inter_eq_left.mpr ve,vc,h]
      have mi := sizes i hi
      have : m i < 4 := by
        by_contra! g
        exact big ⟨i,mem_filter.mpr ⟨hi,by omega⟩,g⟩
      omega
  · refine ⟨G,ge,fun i hi => ?_⟩
    have mi := sizes i hi
    have ne : m i ≠ k := fun e => hex ⟨i,hi,e⟩
    have ti : i ∈ t := mem_filter.mpr ⟨hi,by omega⟩
    refine ⟨lo i ti,?_⟩
    by_cases h2 : m i = 2
    · simpa [h2] using (card_le_card (inter_subset_right (s₁ := G) (s₂ := A i))).trans (small i hi h2)
    have rest : ((t.erase i).biUnion U).card ≤ 2 := by
      refine (total _ U (k-4) (fun a ha => ub a (mem_of_mem_erase ha))).trans ?_
      rw [card_erase_of_mem ti]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (card_le_card ht) 1)).trans
        (slack k s.card hs)
    have g : G = U i ∪ (t.erase i).biUnion U := by
      unfold G
      conv => lhs; rw [← insert_erase ti,biUnion_insert]
    have b := card_le_card (inter_subset_left (s₁ := G) (s₂ := A i))
    have v := card_union_le (U i) ((t.erase i).biUnion U)
    rw [← g, hc i ti] at v
    omega
end Xinghan.SmallDesign
