import Proxy

namespace Xinghan

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem bypass404 : ¬ affordable 404 (windows 404 3) ∧
    ∃ w : ℕ →₀ ℚ, allowed 404 w ∧ ∀ p ∈ windows 404 3,
    (∑ d ∈ (404-p).divisors, w d) =
      if small 404 (404-p) = ∅ then 1 else 0 := by
  constructor
  · have card : 4 ≤ (patterns 404 (windows 404 3)).card := by decide +kernel
    have ha : {3,7} ∈ patterns 404 (windows 404 3) := by decide +kernel
    intro h
    have hb : ({3,7} : Finset ℕ) ∈ pool 404 (windows 404 3) := by
      refine Finset.mem_biUnion.mpr ⟨_,ha,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),by decide,?_⟩⟩
      exact Nat.le_log_of_pow_le (by decide) (by exact (show 2^({3,7} : Finset ℕ).card ≤ 4 by decide).trans card)
    exact (show ¬ (∏ p ∈ ({3,7}:Finset ℕ),p)^2 ≤ 404 by decide) (h _ hb)
  · apply proxy 404 (windows 404 3) {3,5} (by decide)
    · exact fun p hp => Nat.sub_ne_zero_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rw [univ_mem]
      rcases hp with rfl | rfl <;> decide
    · decide
    · decide +kernel

end Xinghan
