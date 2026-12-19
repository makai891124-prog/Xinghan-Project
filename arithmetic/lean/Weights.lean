import Mathlib

namespace Xinghan

def small (N z : ℕ) := z.primeFactors.filter (fun p => p^3 ≤ N)



theorem prodOK (N : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N) :
    Squarefree (∏ p ∈ B, p) ∧ (∀ p ∈ (∏ p ∈ B, p).primeFactors, p^3 ≤ N) ∧
    (∀ z : ℕ, z ≠ 0 → ((∏ p ∈ B, p) ∣ z ↔ B ⊆ small N z)) := by
  have hb : (∏ p ∈ B, p).primeFactors = B :=
    Nat.primeFactors_prod fun p hp => (hB p hp).1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hb] using Nat.squarefree_prod_primeFactors (∏ p ∈ B, p)
  · rw [hb]
    exact fun p hp => (hB p hp).2
  · intro z hz
    have h := Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ B, p) hz
    rw [hb] at h
    rw [h]
    exact ⟨fun hsub p hp => Finset.mem_filter.mpr ⟨hsub hp, (hB p hp).2⟩,
      fun hsub p hp => (Finset.mem_filter.mp (hsub hp)).1⟩

theorem prodNotOne (B : Finset ℕ) (hB : ∀ p ∈ B, Nat.Prime p) (hne : B.Nonempty) :
    (∏ p ∈ B, p) ≠ 1 := by
  intro he
  have hb := Nat.primeFactors_prod hB
  rw [he, Nat.primeFactors_one] at hb
  exact hne.ne_empty hb.symm



theorem realizeWeights (N : ℕ) (Q : Finset (Finset ℕ)) (c : Finset ℕ → ℚ)
    (hN : 0 < N)
    (hQ : ∀ B ∈ Q, B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N) ∧ (∏ p ∈ B, p)^2 ≤ N) :
    ∃ w : ℕ →₀ ℚ, w 1 = 1 ∧
      (∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N) ∧
      ∀ z : ℕ, z ≠ 0 → (∑ d ∈ z.divisors, w d) =
        1 - ∑ B ∈ Q.filter (fun B => B ⊆ small N z), c B := by
  classical
  let w : ℕ →₀ ℚ := Finsupp.single 1 1 -
    ∑ B ∈ Q, Finsupp.single (∏ p ∈ B, p) (c B)
  have hw (d : ℕ) : w d = (if 1 = d then 1 else 0) -
      ∑ B ∈ Q, if (∏ p ∈ B, p) = d then c B else 0 := by
    simp only [w, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw, Finset.sum_eq_zero]
    · simp
    · intro B hB
      exact ite_eq_right (prodNotOne B (fun p hp => ((hQ B hB).2.1 p hp).1) (hQ B hB).1)
  · intro d hd
    by_cases hd1 : d = 1
    · subst d
      simp [Nat.one_le_iff_ne_zero.mpr hN.ne']
    by_cases hex : ∃ B ∈ Q, (∏ p ∈ B, p) = d
    · obtain ⟨B, hB, rfl⟩ := hex
      have h := prodOK N B (hQ B hB).2.1
      exact ⟨(hQ B hB).2.2, h.1, h.2.1⟩
    · apply False.elim
      apply Finsupp.mem_support_iff.mp hd
      rw [hw, Finset.sum_eq_zero]
      · simp [Ne.symm hd1]
      · intro B hB
        exact ite_eq_right (fun he => hex ⟨B, hB, he⟩)
  · intro z hz
    simp only [hw, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := z.divisors) (t := Q), Finset.sum_filter]
    apply congrArg₂ (· - ·)
    · simp [Finset.sum_ite_eq, Nat.mem_divisors, hz]
    · refine Finset.sum_congr rfl fun B hB => ?_
      have h := (prodOK N B (hQ B hB).2.1).2.2 z hz
      simp [Finset.sum_ite_eq, Nat.mem_divisors, hz, h]

end Xinghan

namespace Xinghan



theorem emptySmall (N z : ℕ) (hz : 2 ≤ z) (hzn : z ≤ N) (hbig : N < z^3) :
    small N z = ∅ ↔ z.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧
      N < r^3 ∧ r*s = z := by
  constructor
  · intro h
    by_cases hp : z.Prime
    · exact Or.inl hp
    let r := z.minFac
    let s := z / r
    have hr : r.Prime := Nat.minFac_prime (by omega : z ≠ 1)
    have hd : r ∣ z := Nat.minFac_dvd z
    have he : r*s = z := Nat.mul_div_cancel' hd
    have hrs : r ≤ s := Nat.minFac_le_div (by omega) hp
    have hlarge : N < r^3 := by
      by_contra! hle
      have hm : r ∈ small N z :=
        Finset.mem_filter.mpr ⟨hr.mem_primeFactors hd (by omega), hle⟩
      rw [h] at hm
      exact Finset.notMem_empty _ hm
    refine Or.inr ⟨r, s, hr, ?_, hrs, hlarge, he⟩
    by_contra hcomp
    have hs : 2 ≤ s := hr.two_le.trans hrs
    have hd' : s ∣ z := ⟨r, he.symm.trans (Nat.mul_comm r s)⟩
    have hmin : r ≤ s.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : s ≠ 1)).two_le ((Nat.minFac_dvd s).trans hd')
    apply hlarge.not_ge
    calc
      r^3 = r * r^2 := pow_succ' r 2
      _ ≤ r * s := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hmin 2).trans
        (Nat.minFac_sq_le_self (by omega) hcomp))
      _ = z := he
      _ ≤ N := hzn
  · intro h
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hm
    rcases h with hpz | ⟨r, s, hr, hs, hrs, hlarge, he⟩
    · have hpeq := (Nat.prime_dvd_prime_iff_eq hpr hpz).mp hd
      exact hbig.not_ge (hpeq ▸ hle)
    · rw [← he] at hd
      have hrp : r ≤ p := by
        rcases hpr.dvd_mul.mp hd with h1 | h2
        · exact ((Nat.prime_dvd_prime_iff_eq hpr hr).mp h1).symm.le
        · exact hrs.trans ((Nat.prime_dvd_prime_iff_eq hpr hs).mp h2).symm.le
      exact hlarge.not_ge ((Nat.pow_le_pow_left hrp 3).trans hle)

theorem windowComplementBounds (N j p : ℕ) (hj : 3 ≤ j) (hN : j^3 < N)
    (hp : j * p ≤ (j - 1) * N) :
    2 ≤ N - p ∧ N - p ≤ N ∧ N < (N - p)^3 := by
  have hl : N ≤ j * (N - p) := by
    have hmul : N ≤ j * N := by
      simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ j by omega)
    rw [Nat.mul_sub]
    rw [Nat.sub_mul, one_mul] at hp
    omega
  have hjz : j < N - p := by
    by_contra! h
    apply hN.not_ge
    calc
      N ≤ j * (N-p) := hl
      _ ≤ j*j := Nat.mul_le_mul_left j h
      _ = j^2 := (sq j).symm
      _ ≤ j^3 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨by omega, Nat.sub_le _ _, ?_⟩
  calc
    N ≤ j*(N-p) := hl
    _ < (N-p)*(N-p) := Nat.mul_lt_mul_of_pos_right hjz (by omega)
    _ = (N-p)^2 := (sq _).symm
    _ ≤ (N-p)^3 := Nat.pow_le_pow_right (by omega) (by decide)

theorem emptySmallWindow (N j p : ℕ) (hj : 3 ≤ j) (hN : j^3 < N)
    (hp : j * p ≤ (j - 1) * N) :
    small N (N-p) = ∅ ↔ (N-p).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧
      N < r^3 ∧ r*s = N-p := by
  obtain ⟨hz, hzn, hbig⟩ := windowComplementBounds N j p hj hN hp
  exact emptySmall N (N-p) hz hzn hbig

open scoped Classical in
theorem splitCount (N j : ℕ) (Z : Finset ℕ) (hj : 3 ≤ j) (hN : j^3 < N)
    (hZ : ∀ p ∈ Z, j*p ≤ (j-1)*N) :
    (Z.filter (fun p => small N (N-p) = ∅)).card =
      (Z.filter (fun p => (N-p).Prime)).card +
      (Z.filter (fun p => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r^3 ∧ r*s = N-p)).card := by
  let U := Z.filter (fun p => (N-p).Prime)
  let V := Z.filter (fun p => ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ N < r^3 ∧ r*s = N-p)
  have hdisj : Disjoint U V := by
    refine Finset.disjoint_left.mpr fun p hu hv => ?_
    have hp := (Finset.mem_filter.mp hu).2
    obtain ⟨r, s, hr, hs, _, _, he⟩ := (Finset.mem_filter.mp hv).2
    rw [← he] at hp
    exact Nat.not_prime_mul hr.ne_one hs.ne_one hp
  have hun : Z.filter (fun p => small N (N-p) = ∅) = U ∪ V := by
    ext p
    by_cases hp : p ∈ Z
    · simp only [U, V, Finset.mem_filter, Finset.mem_union, hp, true_and,
        emptySmallWindow N j p hj hN (hZ p hp)]
    · simp [U, V, hp]
  rw [hun, Finset.card_union_of_disjoint hdisj]

end Xinghan

namespace Xinghan



theorem energyFloor (N : ℕ) (Z : Finset ℕ) (hz : ∀ p ∈ Z, N-p ≠ 0)
    (w : ℕ →₀ ℚ) (h1 : w 1 = 1)
    (hw : ∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N) :
    ((Z.filter (fun p => small N (N-p) = ∅)).card : ℚ) ≤
      ∑ p ∈ Z, (∑ d ∈ (N-p).divisors, w d)^2 := by
  classical
  calc
    _ = ∑ p ∈ Z, if small N (N-p) = ∅ then (1 : ℚ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      split_ifs with h
      · have hs : (∑ d ∈ (N-p).divisors, w d) = w 1 := by
          refine Finset.sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hz p hp⟩) ?_
          intro d hd hne
          by_contra hwd
          obtain ⟨_, hsf, hb⟩ := hw d (Finsupp.mem_support_iff.mpr hwd)
          have hsub : d.primeFactors ⊆ small N (N-p) := by
            intro r hr
            exact Finset.mem_filter.mpr
              ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 (hz p hp) hr, hb r hr⟩
          rw [h] at hsub
          have hempty : d.primeFactors = ∅ := Finset.Subset.antisymm hsub (Finset.empty_subset _)
          apply hne
          have hprod := Nat.prod_primeFactors_of_squarefree hsf
          simpa only [hempty, Finset.prod_empty] using hprod.symm
        simp [hs, h1]
      · exact sq_nonneg _

end Xinghan

theorem tripleEnergy (w : ℕ → ℚ) (a b : Fin 6 → ℕ) :
    2 ≤ ∑ i : Fin 6, ((1+w (a i))^2 + (1+w (b i))^2 + (1+w (a i)+w (b i))^2) := by
  calc
    (2 : ℚ) = ∑ _i : Fin 6, (1 / 3 : ℚ) := by norm_num
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (w (a i) - w (b i)),
        sq_nonneg (3 * (w (a i) + w (b i)) + 4)]

theorem cubeEnergy (n : ℕ) (s v : Fin n → ℚ) (hs : ∀ i, (s i)^2 = 1)
    (hv : (∑ i, s i*v i) = 1) : 1 ≤ (n : ℚ) * ∑ i, (v i)^2 := by
  simpa [hv, hs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s v

