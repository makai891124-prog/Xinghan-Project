import Joint

namespace Xinghan

/-- Within one history, binary AND is sufficient and idempotent. -/
theorem serialPulse (A B X : Finset ℕ) :
    pulse (A ∪ B) X = pulse A X * pulse B X := by
  by_cases a : A ⊆ X <;> by_cases b : B ⊆ X <;> simp [pulse,Finset.union_subset_iff,a,b]

theorem factorPulse (B X : Finset ℕ) :
    pulse B X = ∏ p ∈ B, pulse {p} X := by
  induction B using Finset.induction_on with
  | empty => simp [pulse]
  | @insert p B hp ih =>
    rw [Finset.prod_insert hp,← ih,← serialPulse,Finset.singleton_union]

/-- Aggregate measurements have lost the shared row identity.
Even a nonlinear postprocessor of ALL affordable aggregate readings
cannot recover this single missing product on the full cube. -/
theorem noPostprocess (B : Finset ℕ) (hb : B.Nonempty) (N : ℕ)
    (h : N < (∏ p ∈ B, p)^2) :
    ∃ u v : Finset ℕ → ℚ, (∀ X, 0 ≤ u X ∧ 0 ≤ v X) ∧
      obs B.powerset u ∅ = obs B.powerset v ∅ ∧
      (∀ C : Finset ℕ, (∏ p ∈ C, p)^2 ≤ N → obs B.powerset u C = obs B.powerset v C) ∧
      obs B.powerset u B ≠ obs B.powerset v B := by
  obtain ⟨u,v,hpos,hn,ht,he⟩ := hideQuery B B (Finset.Subset.refl B) hb
  refine ⟨u,v,hpos,ht,fun C hc => he C (by rintro rfl; exact h.not_ge hc),?_⟩
  have hf : B.powerset.filter (fun X => B ⊆ X) = {B} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset,Finset.mem_singleton]
    exact ⟨fun a => Finset.Subset.antisymm a.1 a.2,by rintro rfl; simp⟩
  unfold obs
  rw [hf,Finset.sum_singleton,Finset.sum_singleton]
  exact hn

theorem sharedDiscount (I A B : Finset ℕ) :
    editCost I ∅ (A ∪ B) + editCost I ∅ (A ∩ B) =
    editCost I ∅ A + editCost I ∅ B := by
  unfold editCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases a : p ∈ A <;> by_cases b : p ∈ B <;> simp [arc,a,b]

/-- Linear reuse is explicit. The arithmetic budget D=√N satisfies the
exactly same cutoff as a weighted ball, with no Euclidean prior. -/
theorem cheap_ball (N : ℕ) (Z : Finset ℕ) (B : Finset ℕ) (hn : 0 < N) :
    B ∈ cheap N Z ↔ B ⊆ primePool N ∧ B.Nonempty ∧
      B.card ≤ Nat.log 2 (patterns N Z).card ∧ 2 * editCost (primePool N) ∅ B ≤ Real.log N := by
  have h : ∀ p ∈ primePool N, 1 < p := fun _ hp => (univ_mem.mp hp).1.one_lt
  simp only [cheap,gates,queries,Finset.mem_filter,Finset.mem_powerset]
  exact ⟨fun a => ⟨a.1.1,a.1.2.1,a.1.2.2,(gate_ball _ _ _ h a.1.1 hn).mp a.2⟩,
    fun a => ⟨⟨a.1,a.2.1,a.2.2.1⟩,(gate_ball _ _ _ h a.1 hn).mpr a.2.2.2⟩⟩

theorem uniform_obstruction : ¬ Prepared ↔
    ∃ j : ℕ, 3 ≤ j ∧ ∃ K : ℕ, ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m →
      4 ∣ 2*m → Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) →
      (∃ k, PrimeStep.Fall m k ∧ 2*m ≤ j*(m-k)) ∨
      ∃ z, blind (2*m) j z ∧ 0 < power (2*m) j z ∧
        2 * power (2*m) j z ≤ (mass (2*m) j z)^2 := by
  rw [jointReduction]
  unfold graphTarget
  constructor
  · intro hn
    push Not at hn
    obtain ⟨j,hj,K,hbad⟩ := hn
    refine ⟨j,hj,K,fun m hm hk hn h4 hs hg => ?_⟩
    by_cases hf : shortFalls m j
    · have hx := hbad m hm hk hn h4 hs hg hf
      unfold ratioSafe at hx
      push Not at hx
      exact Or.inr hx
    · unfold shortFalls at hf
      push Not at hf
      exact Or.inl hf
  · rintro ⟨j,hj,K,hbad⟩ h
    obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := h j hj K
    rcases hbad m hm hk hn h4 hs hg with ⟨k,hu,hv⟩ | ⟨z,hz,hp,he⟩
    · exact (hf k hu).not_ge hv
    · exact (hr z hz hp).not_ge he

end Xinghan

namespace Xinghan

theorem windows_mono (N j k : ℕ) (h : j ≤ k) : windows N j ⊆ windows N k := by
  intro p hp
  obtain ⟨hr, hpr, hl, hu⟩ := Finset.mem_filter.mp hp
  have hpN := Finset.mem_range.mp hr
  refine Finset.mem_filter.mpr ⟨hr,hpr,hl.trans (Nat.mul_le_mul_right _ h),?_⟩
  have hj : 0 < j := by
    by_contra! hj
    rw [show j = 0 by omega,zero_mul] at hl
    omega
  have hu' : N ≤ j*(N-p) := by
    rw [Nat.sub_mul,one_mul] at hu
    rw [Nat.mul_sub]
    have ht := Nat.mul_le_mul_right N (show 1 ≤ j from hj)
    rw [one_mul] at ht
    omega
  have h' := hu'.trans (Nat.mul_le_mul_right (N-p) h)
  rw [Nat.mul_sub] at h'
  rw [Nat.sub_mul,one_mul]
  omega

theorem activeEnergyMono (N j k : ℕ) (h : j ≤ k) (w : ℕ →₀ ℚ) :
    energy N (activeRows N j) w ≤ energy N (activeRows N k) w := by
  have hs : activeRows N j ⊆ activeRows N k :=
    Finset.filter_subset_filter _ (windows_mono N j k h)
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem excludeLarger (N j : ℕ) (hj : 3 ≤ j) (hn : j^3 < N)
    (hb : ∀ w : ℕ →₀ ℚ, allowed N w → 2 ≤ energy N (activeRows N 3) w) :
    ¬ certificate N j := by
  rintro ⟨w,hw,he⟩
  have lower := (hb w hw).trans (activeEnergyMono N 3 j hj w)
  rw [energyCut N j w hw,split_cast N j hj hn] at he
  have hpos : (0:ℚ) ≤ (((windows N j).filter (fun p => (N-p).Prime)).card : ℚ) := by positivity
  linarith

end Xinghan
