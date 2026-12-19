import JointRows

namespace Xinghan.JointRows
open Xinghan.Uniform Finset

/-- Restrict all small labels to an arbitrary sub-band of
(N^(1/4), N^(1/3)]. This forces every pair beyond the product cutoff. -/
def band (N : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ q ∈ Q, Nat.Prime q ∧ q^3 ≤ N ∧ N < q^4

/-- In pairs, a single prime above the cube root may be appended.
In triples, take r=1. -/
def represented (N j d : ℕ) (Q R : Finset ℕ) : Prop :=
  ∀ p ∈ R, p ∈ windows N j ∧ ∃ A ⊆ Q, A.card = d ∧
    ∃ r : ℕ, (r = 1 ∨ r.Prime ∧ N < r^3) ∧ N-p = (∏ q ∈ A,q)*r

variable {N j d : ℕ} {Q R P T : Finset ℕ} {w : ℕ →₀ ℚ}

theorem exact_labels (hQ : band N Q) {A : Finset ℕ} (ha : A ⊆ Q)
    {r z : ℕ} (hr : r = 1 ∨ r.Prime ∧ N < r^3)
    (hz : z ≠ 0) (he : z = (∏ q ∈ A,q)*r) :
    small N z = A := by
  have hp (q : ℕ) (hq : q ∈ A) := hQ q (ha hq)
  have hprod : (∏ q ∈ A,q) ≠ 0 :=
    left_ne_zero_of_mul (show (∏ q ∈ A,q)*r ≠ 0 by rwa [← he])
  apply Subset.antisymm
  · intro q hq
    obtain ⟨hfac,hcut⟩ := mem_filter.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hfac
    have hd := Nat.dvd_of_mem_primeFactors hfac
    rw [he] at hd
    rcases hpr.dvd_mul.mp hd with h | h
    · have hmem := hpr.mem_primeFactors h hprod
      rwa [Nat.primeFactors_prod fun q hq => (hp q hq).1] at hmem
    · rcases hr with rfl | ⟨hpr',hlt⟩
      · exact (hpr.not_dvd_one h).elim
      · have hqr := (Nat.prime_dvd_prime_iff_eq hpr hpr').mp h
        rw [hqr] at hcut
        exact (hlt.not_ge hcut).elim
  · apply ((prodOK N A fun q hq => ⟨(hp q hq).1,(hp q hq).2.1⟩).2.2 z hz).mp
    exact ⟨r,he⟩

theorem to_layer (hQ : band N Q) (hd : 2 ≤ d) (hR : represented N j d Q R) :
    layer N j d Q R := by
  have h (p : ℕ) (hp : p ∈ R) : p ∈ activeRows N j ∧ label N p ⊆ Q ∧
      (label N p).card = d := by
    obtain ⟨hw,A,ha,hcard,r,hr,he⟩ := hR p hp
    have hz := Nat.sub_ne_zero_of_lt (mem_range.mp (mem_filter.mp hw).1)
    have hl : label N p = A := exact_labels hQ ha hr hz he
    refine ⟨mem_filter.mpr ⟨hw,?_⟩,hl.symm ▸ ha,hl.symm ▸ hcard⟩
    change label N p ≠ ∅
    rw [hl]
    exact (card_pos.mp (show 0 < A.card by omega)).ne_empty
  refine ⟨⟨fun _ hp => (h _ hp).1,fun p hp =>
    ⟨hd.trans (h p hp).2.2.ge,fun a ha b hb _ => ?_⟩⟩,fun _ hp => (h _ hp).2⟩
  rcases le_total a b with hle | hle
  · exact ((hQ a ((h p hp).2.1 ha)).2.2).trans_le
      (by rw [show a^4 = (a*a)^2 by ring]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_left a hle) _)
  · exact ((hQ b ((h p hp).2.1 hb)).2.2).trans_le
      (by rw [show b^4 = (b*b)^2 by ring]
          exact Nat.pow_le_pow_left (Nat.mul_le_mul_right b hle) _)

/-- For each k, either many internal pairs or many external triples
must remain. This holds for every rational threshold from 1/3 to 1/2. -/
theorem quantitative (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (k h m a b : ℕ) (ha : deficit N h Q P + a ≤ h*(k+1).choose 2)
    (hb : k*m + excess N m Q T + b ≤ T.card) (c : ℚ)
    (hl : 1 ≤ 3*c) (hu : 2*c ≤ 1) (hw : allowed N w) :
    min ((a:ℚ)*(1-2*c)^2) ((b:ℚ)*(3*c-1)^2) ≤ energy N (activeRows N j) w := by
  obtain ⟨U,hU,he⟩ := partition_bound hp ht hw hl hu
  apply le_trans _ he
  rcases le_or_gt U.card k with hv | hv
  · have hm := (trimming N m T hU).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right m hv) _)
    have hbc : b ≤ (outside N T U).card := by omega
    exact (min_le_right _ _).trans (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbc) (sq_nonneg _)))
  · have hm := (ha.trans (Nat.mul_le_mul_left h (Nat.choose_le_choose 2 hv))).trans
      (internal_bound N h P hU)
    have hac : a ≤ (inside N P U).card := by omega
    exact (min_le_left _ _).trans (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hac) (sq_nonneg _)) (by positivity))

def margin (N j B : ℕ) : Prop :=
  ∃ Q P T : Finset ℕ, band N Q ∧ represented N j 2 Q P ∧ represented N j 3 Q T ∧
    ∃ k h m : ℕ, deficit N h Q P + B ≤ h * (k+1).choose 2 ∧
      k*m + excess N m Q T + B ≤ T.card

theorem margin_bound {B : ℕ} (hb : margin N j B) (hw : allowed N w) :
    (B:ℚ) ≤ 25 * energy N (activeRows N j) w := by
  obtain ⟨Q,P,T,hQ,hP,hT,k,h,m,ha,hb⟩ := hb
  have e := quantitative (to_layer hQ (by decide) hP) (to_layer hQ (by decide) hT)
    k h m B B ha hb (2/5) (by norm_num) (by norm_num) hw
  norm_num at e
  linarith

/-- Uniform over all allowed weight choices. No asymptotic sieve or
prime-distribution hypothesis is silently added. -/
theorem grow (n : ℕ → ℕ) (j : ℕ) (f : ℕ → ℕ →₀ ℚ)
    (hw : ∀ i, allowed (n i) (f i)) (B : ℕ → ℕ)
    (hB : Filter.Tendsto B Filter.atTop Filter.atTop)
    (hm : ∀ᶠ i in Filter.atTop, margin (n i) j (B i)) :
    Filter.Tendsto (fun i => energy (n i) (activeRows (n i) j) (f i))
      Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨t,ht⟩ := exists_nat_gt (25*b)
  filter_upwards [hm,Filter.tendsto_atTop.1 hB t] with i hi hi'
  have hf : (t:ℚ) ≤ (B i:ℚ) := Nat.cast_le.mpr hi'
  have h := margin_bound hi (hw i)
  linarith

theorem refute_band (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → margin (2*m) j 50) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,K,fun m hm hk hn h4 hs' hg => ?_⟩
  by_cases hf : shortFalls m j
  · refine Or.inr ((Parity.complete _ _ (by omega)).mpr fun w hw => ?_)
    have he := margin_bound (hs m hm hk hn h4 hs' hg hf) hw
    norm_num at he
    linarith
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.JointRows
