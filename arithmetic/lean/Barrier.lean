import Mathlib
import Window

namespace Xinghan


theorem thinRow (N z : ℕ) (hz : z ≠ 0) (w : ℕ →₀ ℚ) (h1 : w 1 = 1)
    (hw : ∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N)
    (hthin : ∀ a ∈ small N z, ∀ b ∈ small N z, a ≠ b → N < (a*b)^2) :
    (∑ d ∈ z.divisors, w d) = 1 + ∑ p ∈ small N z, w p := by
  classical
  have hnot : 1 ∉ small N z := by
    intro h
    exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  have hsub : insert 1 (small N z) ⊆ z.divisors := by
    intro d hd
    refine Nat.mem_divisors.mpr ⟨?_, hz⟩
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact one_dvd _
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1
  calc
    _ = ∑ d ∈ insert 1 (small N z), w d := by
      symm
      refine Finset.sum_subset hsub ?_
      intro d hd hbad
      by_contra hwne
      obtain ⟨hsize, hsf, hfac⟩ := hw d (Finsupp.mem_support_iff.mpr hwne)
      have hs : d.primeFactors ⊆ small N z := by
        intro p hp
        exact Finset.mem_filter.mpr
          ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hz hp, hfac p hp⟩
      have hprod := Nat.prod_primeFactors_of_squarefree hsf
      apply hbad
      by_cases hn : d.primeFactors.Nonempty
      · obtain ⟨a, ha⟩ := hn
        have he : d.primeFactors = {a} := by
          ext b
          rw [Finset.mem_singleton]
          refine ⟨fun hb => ?_, fun h => h.symm ▸ ha⟩
          by_contra hne
          have hc := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hb)
            (Nat.prime_of_mem_primeFactors ha)).mpr hne
          have hdvd : b*a ∣ d := hc.mul_dvd_of_dvd_of_dvd
            (Nat.dvd_of_mem_primeFactors hb) (Nat.dvd_of_mem_primeFactors ha)
          have hle : b*a ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero) hdvd
          exact (hthin b (hs hb) a (hs ha) hne).not_ge
            ((Nat.pow_le_pow_left hle 2).trans hsize)
        rw [he, Finset.prod_singleton] at hprod
        exact Finset.mem_insert_of_mem (hprod ▸ hs ha)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty] at hprod
        exact Finset.mem_insert.mpr (Or.inl hprod.symm)
    _ = _ := by rw [Finset.sum_insert hnot, h1]

end Xinghan

namespace Xinghan

theorem packedEnergy (Z U : Finset ℕ) (u v t a b : Fin 6 → ℕ) (w r : ℕ → ℚ)
    (hs : U ⊆ Z) (he : ∀ p ∈ U, r p = 1)
    (f : Fin 3 × Fin 6 → ℕ)
    (hf : ∀ i, f (0,i) = u i ∧ f (1,i) = v i ∧ f (2,i) = t i)
    (hi : Function.Injective f) (hm : ∀ x, f x ∈ Z \ U)
    (hr : ∀ i, r (u i) = 1 + w (a i) ∧ r (v i) = 1 + w (b i) ∧
      r (t i) = 1 + w (a i) + w (b i)) :
    (U.card : ℚ) + 2 ≤ ∑ p ∈ Z, (r p)^2 := by
  have hU : (∑ p ∈ U, (r p)^2) = (U.card : ℚ) := by
    calc
      _ = ∑ _p ∈ U, (1 : ℚ) := Finset.sum_congr rfl fun p hp => by rw [he p hp, one_pow]
      _ = _ := by simp
  have him : Finset.univ.image f ⊆ Z \ U := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact hm x
  have htr : (2 : ℚ) ≤ ∑ p ∈ Finset.univ.image f, (r p)^2 := by
    rw [Finset.sum_image hi.injOn, Fintype.sum_prod_type, Fin.sum_univ_three,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (tripleEnergy w a b).trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    obtain ⟨hu, hv, ht⟩ := hf i
    obtain ⟨hu', hv', ht'⟩ := hr i
    rw [hu, hv, ht, hu', hv', ht']
  rw [← Finset.sum_sdiff hs, hU, add_comm (U.card : ℚ)]
  exact add_le_add (htr.trans (Finset.sum_le_sum_of_subset_of_nonneg him
    (fun p _ _ => sq_nonneg (r p)))) le_rfl

end Xinghan

namespace Xinghan

def sixRows (N j : ℕ) (a b : Fin 6 → ℕ) (f : Fin 3 × Fin 6 → ℕ) : Prop :=
  Function.Injective f ∧ (∀ x, f x ∈ windows N j) ∧
    ∀ i, a i ≠ b i ∧ N < (a i*b i)^2 ∧
      small N (N-f (0,i)) = {a i} ∧ small N (N-f (1,i)) = {b i} ∧
      small N (N-f (2,i)) = {a i, b i}

theorem sixFloor (N j : ℕ) (a b : Fin 6 → ℕ) (f : Fin 3 × Fin 6 → ℕ)
    (hs : sixRows N j a b f) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (((windows N j).filter (fun p => small N (N-p) = ∅)).card : ℚ) + 2 ≤
      energy N (windows N j) w := by
  obtain ⟨hi,hm,hpat⟩ := hs
  let Z := windows N j
  let U := Z.filter (fun p => small N (N-p) = ∅)
  let r := fun p => ∑ d ∈ (N-p).divisors, w d
  have hz (p : ℕ) (hp : p ∈ Z) : N-p ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have he : ∀ p ∈ U, r p = 1 := by
    intro p hp
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hp
    have ht := thinRow N (N-p) (hz p h) w hw.1 hw.2 (by simp [he])
    simpa [he,r] using ht
  have h1 : ∀ x, f x ∈ Z \ U := by
    rintro ⟨k,i⟩
    refine Finset.mem_sdiff.mpr ⟨hm _, ?_⟩
    intro hx
    have h := (Finset.mem_filter.mp hx).2
    obtain ⟨_,_,hu,hv,ht⟩ := hpat i
    fin_cases k
    · change small N (N-f (0,i)) = ∅ at h
      simp [hu] at h
    · change small N (N-f (1,i)) = ∅ at h
      simp [hv] at h
    · change small N (N-f (2,i)) = ∅ at h
      simp [ht] at h
  have hone (p c : ℕ) (hp : p ∈ Z) (hc : small N (N-p) = {c}) : r p = 1 + w c := by
    have ht := thinRow N (N-p) (hz p hp) w hw.1 hw.2 (by simp [hc])
    simpa only [hc, Finset.sum_singleton] using ht
  refine packedEnergy Z U (fun i => f (0,i)) (fun i => f (1,i)) (fun i => f (2,i))
    a b w r (Finset.filter_subset _ _) he f (fun _ => ⟨rfl,rfl,rfl⟩) hi h1 ?_
  intro i
  obtain ⟨hne,hb,hu,hv,ht⟩ := hpat i
  refine ⟨hone _ _ (hm _) hu, hone _ _ (hm _) hv, ?_⟩
  have hthin : ∀ c ∈ small N (N-f (2,i)), ∀ d ∈ small N (N-f (2,i)), c ≠ d → N < (c*d)^2 := by
    rw [ht]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intro c hc d hd hcd
    rcases hc with hc | hc <;> rcases hd with hd | hd <;> subst c <;> subst d
    · contradiction
    · exact hb
    · rw [mul_comm]
      exact hb
    · contradiction
  have hw' := thinRow N _ (hz _ (hm (2,i))) w hw.1 hw.2 hthin
  rw [ht, Finset.sum_pair hne, ← add_assoc] at hw'
  exact hw'

theorem sixObstruct (N j : ℕ) (a b : Fin 6 → ℕ) (f : Fin 3 × Fin 6 → ℕ)
    (hj : 3 ≤ j) (hN : j^3 < N) (hs : sixRows N j a b f) : ¬certificate N j := by
  rintro ⟨w,hw,h⟩
  have he := sixFloor N j a b f hs w hw
  rw [split_cast N j hj hN] at he
  have hn : (0 : ℚ) ≤ ((windows N j).filter (fun p => (N-p).Prime)).card := by positivity
  linarith only [he,hn,h]

end Xinghan

