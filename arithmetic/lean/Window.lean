import Mathlib
import Sieve

namespace Xinghan

def windows (N j : ℕ) := (Finset.range N).filter (fun p =>
  Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N)

theorem pairGap (N j : ℕ) (hj : 3 ≤ j) (hN : j^3 < N) (h4 : 4 ∣ N) :
    ((windows N j).filter (fun p => (N-p).Prime)).card < 2 ↔
      ∀ p ∈ windows N j, ¬ (N-p).Prime := by
  constructor
  · intro hc p hp hq
    obtain ⟨hrange, hprime, hlo, hhi⟩ := Finset.mem_filter.mp hp
    have hpN := Finset.mem_range.mp hrange
    have hpos := hprime.pos
    have htwice : N - (N-p) = p := Nat.sub_sub_self hpN.le
    have hw : N-p ∈ windows N j := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, ?_⟩
      rw [Nat.sub_mul, one_mul] at hhi
      rw [Nat.mul_sub, Nat.sub_mul, one_mul]
      omega
    have hne : p ≠ N-p := by
      intro he
      have hlarge : 27 < N := lt_of_le_of_lt (Nat.pow_le_pow_left hj 3) hN
      obtain ⟨k, hk⟩ := h4
      rcases hprime.eq_two_or_odd with htwo | hodd <;> omega
    apply (not_lt_of_ge (show 2 ≤ ((windows N j).filter (fun p => (N-p).Prime)).card from ?_)) hc
    exact Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hq⟩,
      N-p, Finset.mem_filter.mpr ⟨hw, htwice.symm ▸ hprime⟩, hne⟩
  · intro h
    have hempty : (windows N j).filter (fun p => (N-p).Prime) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (Finset.mem_filter.mp hp).elim (h p)
    simp [hempty]

end Xinghan

namespace Xinghan

open scoped Classical in
noncomputable def semiRows (N j : ℕ) :=
  (windows N j).filter (fun p => ∃ r s : ℕ,
    r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r^3 ∧ r*s = N-p)

def certificate (N j : ℕ) : Prop :=
  ∃ w : ℕ →₀ ℚ, allowed N w ∧ energy N (windows N j) w < ((semiRows N j).card : ℚ) + 2

theorem split_cast (N j : ℕ) (hj : 3 ≤ j) (hN : j^3 < N) :
    (((windows N j).filter (fun p => small N (N-p) = ∅)).card : ℚ) =
    (((windows N j).filter (fun p => (N-p).Prime)).card : ℚ) + (semiRows N j).card := by
  have h := splitCount N j (windows N j) hj hN
    (fun _ h => (Finset.mem_filter.mp h).2.2.2)
  exact_mod_cast h

theorem noPairOfCertificate (N j : ℕ) (hj : 3 ≤ j) (hN : j^3 < N) (h4 : 4 ∣ N)
    (hc : certificate N j) : ∀ p ∈ windows N j, ¬ (N-p).Prime := by
  obtain ⟨w,hw,he⟩ := hc
  have hz : ∀ p ∈ windows N j, N-p ≠ 0 := fun p hp =>
    Nat.sub_ne_zero_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have h := lt_of_le_of_lt (energyFloor N _ hz w hw.1 hw.2) he
  rw [split_cast N j hj hN] at h
  apply (pairGap N j hj hN h4).mp
  have hl : (((windows N j).filter (fun p => (N-p).Prime)).card : ℚ) < 2 := by
    linarith only [h]
  exact_mod_cast hl

theorem certificate_iff_noPair (N j : ℕ) (hj : 3 ≤ j) (hN : j^3 < N) (h4 : 4 ∣ N)
    (ha : affordable N (windows N j)) :
    certificate N j ↔ ∀ p ∈ windows N j, ¬ (N-p).Prime := by
  refine ⟨noPairOfCertificate N j hj hN h4, ?_⟩
  intro hp
  have hz : ∀ p ∈ windows N j, N-p ≠ 0 := fun p h =>
    Nat.sub_ne_zero_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  obtain ⟨w,hw,_,he,_⟩ := affordable_exact N _ (by omega) hz ha
  refine ⟨w,hw,?_⟩
  rw [he, split_cast N j hj hN]
  have hc : (((windows N j).filter (fun p => (N-p).Prime)).card : ℚ) < 2 := by
    exact_mod_cast (pairGap N j hj hN h4).mpr hp
  linarith only [hc]

/-- Under a per-instance product bound it is enough to check the arithmetic condition.
    This theorem does not assert that any such N exists. -/
theorem certificateByPatterns (N j : ℕ) (hj : 3 ≤ j) (hN : j^3 < N) (h4 : 4 ∣ N)
    (ha : affordable N (windows N j)) :
    (∃ w : ℕ →₀ ℚ, w 1 = 1 ∧
      (∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N) ∧
      (∑ p ∈ windows N j, (∑ d ∈ (N-p).divisors, w d)^2) <
        ((semiRows N j).card : ℚ) + 2) ↔ ∀ p ∈ windows N j, ¬ (N-p).Prime := by
  rw [← certificate_iff_noPair N j hj hN h4 ha]
  simp only [certificate, allowed, energy, and_assoc]

end Xinghan

