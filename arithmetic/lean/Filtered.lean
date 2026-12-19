import Projected
import LogScale
import DualBarrier

namespace Xinghan

def blind (N j : ℕ) (z : ℕ → ℚ) : Prop :=
  ∀ B ∈ cheap N (activeRows N j),
    (∑ p ∈ activeRows N j, z p * pulse B (small N (N-p))) = 0

theorem activeNZ (N j p : ℕ) (hp : p ∈ activeRows N j) : N-p ≠ 0 :=
  Nat.sub_ne_zero_of_lt (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)

/-- The dual depends only on moments up to logarithmic order, but retains
the multiplicative cutoff on every one of these moments. -/
theorem blind_iff (N j : ℕ) (hN : 0 < N) (z : ℕ → ℚ) :
    blind N j z ↔ admissibleDual N j z := by
  constructor
  · intro h w hw
    obtain ⟨c,hc⟩ := compressRows N _ (activeNZ N j) w hw
    calc
      _ = ∑ p ∈ activeRows N j, ∑ B ∈ cheap N (activeRows N j),
          (-c B) * (z p * pulse B (small N (N-p))) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hc p hp,sub_right_comm,sub_self,zero_sub,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun B _ => ?_
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun B hb => ?_
        rw [← Finset.mul_sum,h B hb,mul_zero]
  intro h B hb
  obtain ⟨hq,hm⟩ := Finset.mem_filter.mp hb
  obtain ⟨hs,hn,_⟩ := Finset.mem_filter.mp hq
  have hp : ∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N :=
    fun p h => univ_mem.mp (Finset.mem_powerset.mp hs h)
  obtain ⟨sf,hf,he⟩ := prodOK N B hp
  have hd := prodNotOne B (fun p h => (hp p h).1) hn
  rw [← (dualColumns N j hN z).mp h _ hd ⟨hm,sf,hf⟩]
  refine Finset.sum_congr rfl fun p h => ?_
  simp [pulse,he _ (activeNZ N j p h)]

def mass (N j : ℕ) (z : ℕ → ℚ) := ∑ p ∈ activeRows N j, z p
def power (N j : ℕ) (z : ℕ → ℚ) := ∑ p ∈ activeRows N j, (z p)^2

theorem rescaleScore (N j : ℕ) (z : ℕ → ℚ) (t : ℚ) :
    dualScore N j (fun p => t*z p) = 2*t*mass N j z - t^2*power N j z := by
  unfold dualScore mass power
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def ratioSafe (N j : ℕ) : Prop :=
  ∀ z : ℕ → ℚ, blind N j z → 0 < power N j z → (mass N j z)^2 < 2 * power N j z

theorem ratio_iff (N j : ℕ) (hN : 0 < N) :
    ratioSafe N j ↔ ∀ z, admissibleDual N j z → dualScore N j z < 2 := by
  constructor
  · intro h z hz
    have e : dualScore N j z = 2 * mass N j z - power N j z := by
      simpa using rescaleScore N j z 1
    have hq : 0 ≤ power N j z := Finset.sum_nonneg fun p _ => sq_nonneg _
    rcases hq.eq_or_lt with hq | hq
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (s := activeRows N j) (f := fun p => (z p)^2) (fun _ _ => sq_nonneg _)).mp hq.symm
      have hzero : mass N j z = 0 := by
        exact Finset.sum_eq_zero fun p hp => sq_eq_zero_iff.mp (he p hp)
      rw [e,hzero,← hq]
      norm_num
    · have hr := h z ((blind_iff N j hN z).mpr hz) hq
      rw [e]
      nlinarith [sq_nonneg (mass N j z - 2)]
  intro h z hz hp
  let t := mass N j z / power N j z
  have ht : blind N j (fun p => t*z p) := by
    intro B hB
    simp only [mul_assoc,← Finset.mul_sum,hz B hB,mul_zero]
  have hv := h _ ((blind_iff N j hN _).mp ht)
  rw [rescaleScore] at hv
  have e : 2*t*mass N j z - t^2 * power N j z = (mass N j z)^2 / power N j z := by
    unfold t
    field_simp
    ring
  rw [e] at hv
  exact (div_lt_iff₀ hp).mp hv

/-- The exact arithmetic task including all its quantifiers and local GRH.
No product bound stronger than the original one is imposed. -/
theorem exactWindowReduction : Prepared ↔ target ratioSafe := by
  constructor
  · intro h j hj K
    obtain ⟨N,hn,hk,hjN,h4,hsize,hgrh,w,h1,hw,he⟩ := h j hj K
    have hc : certificate N j := ⟨w,⟨h1,hw⟩,he⟩
    obtain ⟨hp,hr⟩ := (exactDual N j hj hjN h4).mp hc
    exact ⟨N,hn,hk,hjN,h4,hsize,hgrh,hp,(ratio_iff N j (by omega)).mpr hr⟩
  · intro h
    unfold Prepared
    intro localGRH primes semis upper j hj K
    obtain ⟨N,hn,hk,hjN,h4,hsize,hgrh,hp,hr⟩ := h j hj K
    obtain ⟨w,⟨h1,hw⟩,he⟩ := (exactDual N j hj hjN h4).mpr
      ⟨hp,(ratio_iff N j (by omega)).mp hr⟩
    exact ⟨N,hn,hk,hjN,h4,hsize,hgrh,w,h1,hw,he⟩

end Xinghan
