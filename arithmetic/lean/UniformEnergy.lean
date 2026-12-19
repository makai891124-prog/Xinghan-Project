import ReuseBudget

namespace Xinghan.Uniform

def cost (c x : ℚ) := min 1 ((1 + 2*c) * (1+x)^2 / c)

theorem cost_nonneg {c : ℚ} (hc : 0 < c) (x : ℚ) : 0 ≤ cost c x := by
  unfold cost
  exact le_min (by norm_num) (by positivity)

theorem cost_charge {c : ℚ} (hc : 0 < c) (x : ℚ) :
    c * cost c x ≤ (1 + 2*c) * (1+x)^2 := by
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp (min_le_right _ _)

theorem unsat {c x : ℚ} (hc : 0 < c) (hx : cost c x ≠ 1) :
    2*(1+2*c)*(1+x)-c ≤ (1+2*c) * cost c x := by
  have h : cost c x = (1 + 2*c) * (1+x)^2 / c := by
    rcases min_choice 1 ((1 + 2*c) * (1+x)^2 / c) with h | h
    · exact (hx h).elim
    · exact h
  rw [h,← mul_div_assoc]
  apply (le_div_iff₀ hc).mpr
  nlinarith only [sq_nonneg ((1+2*c)*(1+x)-c)]

/-- A mixed thin row has a fixed charge regardless of the signs of its
weights. Clipping each coordinate at one keeps the loss on exceptional
labels bounded even if the weights themselves are arbitrarily large. -/
theorem mixed (A : Finset ℕ) (x : ℕ → ℚ) (c : ℚ) (hc : 0 < c) (ha : 2 ≤ A.card) :
    1 ≤ (1 + 2*c) * (1 + ∑ q ∈ A, x q)^2 + ∑ q ∈ A, cost c (x q) := by
  by_cases h : ∃ q ∈ A, cost c (x q) = 1
  · obtain ⟨q,hq,he⟩ := h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact he.ge.trans (Finset.single_le_sum (fun i _ => cost_nonneg hc (x i)) hq)
  push Not at h
  have h₁ := Finset.sum_le_sum (s := A) (fun q hq => unsat hc (h q hq))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib] at h₁
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂ : (2:ℚ) ≤ A.card := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*c by positivity)
  nlinarith only [h₁,sq_nonneg ((1+2*c) * (1 + ∑ q ∈ A, x q) + 1),
    mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 2+3*c by positivity)]

def label (N p : ℕ) := small N (N-p)

def solos (N j : ℕ) :=
  (activeRows N j).filter (fun p => (label N p).card = 1)

def pack (N j : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ activeRows N j ∧ ∀ p ∈ T, 2 ≤ (label N p).card ∧
    ∀ a ∈ label N p, ∀ b ∈ label N p, a ≠ b → N < (a*b)^2

def load (N : ℕ) (T : Finset ℕ) (q : ℕ) : ℚ :=
  ((T.filter (fun p => q ∈ label N p)).card : ℚ)

def overload (N j : ℕ) (T : Finset ℕ) (c : ℚ) : ℚ :=
  ∑ q ∈ primePool N, max 0 (load N T q - c * load N (solos N j) q)

theorem load_sum (N : ℕ) (T : Finset ℕ) (f : ℕ → ℚ) :
    ∑ p ∈ T, ∑ q ∈ label N p, f q =
      ∑ q ∈ primePool N, load N T q * f q := by
  have he (p : ℕ) : label N p ⊆ primePool N := by
    intro q h
    obtain ⟨hm,hu⟩ := Finset.mem_filter.mp h
    exact univ_mem.mpr ⟨Nat.prime_of_mem_primeFactors hm,hu⟩
  calc
    _ = ∑ p ∈ T, ∑ q ∈ primePool N, if q ∈ label N p then f q else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (he p)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl

theorem solos_bound (N j : ℕ) (c : ℚ) (hc : 0 < c)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (∑ q ∈ primePool N, c * load N (solos N j) q * cost c (w q)) ≤
      (1+2*c) * energy N (solos N j) w := by
  simp only [mul_assoc]
  rw [← Finset.mul_sum,← load_sum _ _ (fun q => cost c (w q))]
  unfold energy
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hs
  have hr : ∀ a ∈ small N (N-p), ∀ b ∈ small N (N-p), a ≠ b → N < (a*b)^2 := by
    unfold label at hq
    simp [hq]
  rw [thinRow N _ (activeNZ N j p hm) w hw.1 hw.2 hr]
  change c * (∑ r ∈ label N p, cost c (w r)) ≤ (1+2*c) * (1 + ∑ r ∈ label N p, w r)^2
  rw [hq,Finset.sum_singleton,Finset.sum_singleton]
  exact cost_charge hc _

theorem pack_bound (N j : ℕ) (T : Finset ℕ) (ht : pack N j T)
    (c : ℚ) (hc : 0 < c) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (T.card : ℚ) ≤ (1+2*c) * energy N T w +
      ∑ q ∈ primePool N, load N T q * cost c (w q) := by
  unfold energy
  rw [← load_sum _ _ (fun q => cost c (w q)),Finset.mul_sum,← Finset.sum_add_distrib]
  have hc' : (T.card : ℚ) = ∑ _p ∈ T, (1:ℚ) := by simp
  rw [hc']
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hk,hu⟩ := ht.2 p hp
  rw [thinRow N _ (activeNZ N j p (ht.1 hp)) w hw.1 hw.2 hu]
  exact mixed _ _ c hc hk

theorem accounting (N j : ℕ) (T : Finset ℕ) (c : ℚ) (hc : 0 < c)
    (w : ℕ →₀ ℚ) :
    (∑ q ∈ primePool N, load N T q * cost c (w q)) ≤
    (∑ q ∈ primePool N, c * load N (solos N j) q * cost c (w q)) + overload N j T c := by
  unfold overload
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h : cost c (w q) ≤ 1 := min_le_left _ _
  rw [← sub_le_iff_le_add',← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (cost_nonneg hc _)).trans
    (mul_le_of_le_one_right (le_max_left _ _) h)

/-- A one-sided aggregate defect of the two label histograms suffices.
No pairwise frequency estimate or weight bound is required. -/
theorem aggregate (N j : ℕ) (T : Finset ℕ) (ht : pack N j T)
    (c : ℚ) (hc : 0 < c) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (T.card : ℚ) - overload N j T c ≤ (1+2*c) * energy N (activeRows N j) w := by
  have hd : Disjoint T (solos N j) := by
    refine Finset.disjoint_left.mpr fun p h g => ?_
    have hh := (ht.2 p h).1
    rw [(Finset.mem_filter.mp g).2] at hh
    omega
  have he : energy N T w + energy N (solos N j) w ≤ energy N (activeRows N j) w := by
    unfold energy
    rw [← Finset.sum_union hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset ht.1 (Finset.filter_subset _ _)) (fun _ _ _ => sq_nonneg _)
  have ht' := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+2*c by positivity)
  linarith only [ht',pack_bound N j T ht c hc w hw,accounting N j T c hc w,solos_bound N j c hc w hw]

def sufficient (N j : ℕ) : Prop :=
  ∃ T : Finset ℕ, pack N j T ∧ ∃ c : ℚ, 0 < c ∧
    overload N j T c + 2*(1+2*c) ≤ (T.card : ℚ)

theorem energy_ge_two (N j : ℕ) (h : sufficient N j)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  obtain ⟨T,ht,c,hc,hT⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < 1+2*c by positivity)
  exact (show (1+2*c)*2 ≤ (T.card : ℚ) - overload N j T c by linarith only [hT]).trans
    (aggregate N j T ht c hc w hw)

/-- The asymptotic hypothesis below remains open. It involves only
incidences in the central third and may ignore the prime-complement count. -/
theorem conditional_refutation (K : ℕ)
    (eventual : ∀ N : ℕ, K ≤ N → 4 ∣ N → LocalGRH N → sufficient N 3) :
    ¬ Prepared := by
  intro claim
  obtain ⟨N,_,hk,hn,h4,_,hg,w,h1,hw,he⟩ := claim 3 (by decide) K
  exact excludeLarger N 3 (by decide) hn
    (energy_ge_two N 3 (eventual N hk h4 hg)) ⟨w,⟨h1,hw⟩,he⟩



/-- Any label which occurs in a mixed thin row exceeds the sixth root
of N. This uses both the upper bound on each prime and the lower bound
on each distinct pair. -/
theorem label_floor {N j L : ℕ} {T : Finset ℕ} (ht : pack N j T)
    (hL : L^6 ≤ N) {p q : ℕ} (hp : p ∈ T) (hq : q ∈ label N p) :
    L < q := by
  obtain ⟨hk,hu⟩ := ht.2 p hp
  obtain ⟨r,hr,hrq⟩ : ∃ r ∈ label N p, r ≠ q := by
    by_contra! h
    have he : label N p ⊆ {q} := fun r hh => Finset.mem_singleton.mpr (h _ hh)
    have := Finset.card_le_card he
    rw [Finset.card_singleton] at this
    omega
  have hr' : r^3 ≤ N := (Finset.mem_filter.mp hr).2
  have hpair := hu q hq r hr hrq.symm
  by_contra! hqL
  apply (Nat.pow_lt_pow_left hpair (by decide : 3 ≠ 0)).not_ge
  calc
    _ = q^6 * (r^3)^2 := by ring
    _ ≤ N * N^2 := Nat.mul_le_mul ((Nat.pow_le_pow_left hqL 6).trans hL)
      (Nat.pow_le_pow_left hr' 2)
    _ = N^3 := by ring

theorem load_cap {N j L : ℕ} {T : Finset ℕ} (ht : pack N j T)
    (h0 : 0 < L) (hL : L^6 ≤ N) (q : ℕ) : load N T q ≤ ((N/L : ℕ) : ℚ) := by
  let U := T.filter (fun p => q ∈ label N p)
  have data (p : ℕ) (hp : p ∈ U) :
      (N-p)/q * q = N-p ∧ p < N ∧ L < q ∧ 0 < N-p := by
    obtain ⟨htp,hq⟩ := Finset.mem_filter.mp hp
    have hq' := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hpn := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (ht.1 htp)).1).1
    exact ⟨Nat.div_mul_cancel hq',hpn,label_floor ht hL htp hq,by omega⟩
  have hu : U.card ≤ (Finset.Icc 1 (N/L)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (N-p)/q) ?_ ?_
    · intro p hp
      obtain ⟨he,hn,hq,hpos⟩ := data p hp
      apply Finset.mem_Icc.mpr
      refine ⟨?_,(Nat.le_div_iff_mul_le h0).mpr ?_⟩
      · by_contra! hz
        rw [show (N-p)/q = 0 from Nat.lt_one_iff.mp hz,zero_mul] at he
        omega
      · exact (Nat.mul_le_mul_left _ hq.le).trans (he.le.trans (Nat.sub_le _ _))
    · intro p hp r hr he
      have h₁ := data p hp
      have h₂ := data r hr
      have he' : (N-p)/q*q = (N-r)/q*q := congrArg (fun a => a*q) he
      omega
  have hc : U.card ≤ N/L := by simpa using hu
  change (U.card:ℚ) ≤ _
  exact_mod_cast hc

/-- A single observed solo row per used prime label suffices. The
estimates do not require the solo multiplicities to grow. -/
theorem sparse_coverage {N j L : ℕ} {T : Finset ℕ} (ht : pack N j T)
    (h0 : 0 < L) (hL : L^6 ≤ N)
    (hcov : ∀ p ∈ T, ∀ q ∈ label N p, ∃ r ∈ solos N j, q ∈ label N r)
    (hs : 2 + 4 * (N/L) ≤ T.card) : sufficient N j := by
  have hL' : L ≤ N := (Nat.le_self_pow (by decide) L).trans hL
  let c : ℚ := ((N / L : ℕ) : ℚ)
  have hc : 0 < c := by
    unfold c
    exact_mod_cast Nat.div_pos hL' h0
  have ho : overload N j T c = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [max_eq_left_iff,sub_nonpos]
    by_cases h : (T.filter (fun p => q ∈ label N p)).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨hpt,hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨r,hr,he⟩ := hcov _ hpt _ hq
      have hm : 1 ≤ load N (solos N j) q := by
        unfold load
        exact_mod_cast Finset.card_pos.mpr
          (show ((solos N j).filter (fun s => q ∈ label N s)).Nonempty from
            ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩⟩)
      exact (load_cap ht h0 hL q).trans (le_mul_of_one_le_right hc.le hm)
    · have he : load N T q = 0 := by simp [load,Finset.not_nonempty_iff_eq_empty.mp h]
      rw [he]
      exact mul_nonneg hc.le (by unfold load; positivity)
  refine ⟨T,ht,c,hc,?_⟩
  rw [ho,zero_add]
  have h : 2+4*c ≤ (T.card:ℚ) := by unfold c; exact_mod_cast hs
  linarith



/-- Four labels would give two disjoint products above the square root
whose product divides the complement itself. -/
theorem rank_three {N j p : ℕ} {T : Finset ℕ} (ht : pack N j T)
    (hp : p ∈ T) : (label N p).card ≤ 3 := by
  by_contra! h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := Finset.three_lt_card_iff.mp h
  let A : Finset ℕ := {a,b,c,d}
  have hs : A ⊆ small N (N-p) := by
    change A ⊆ label N p
    simp [A,Finset.insert_subset_iff,ha,hb,hc,hd]
  have hn := activeNZ N j p (ht.1 hp)
  have hfac : ∀ r ∈ A, Nat.Prime r ∧ r^3 ≤ N := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (hs hr)
    exact ⟨Nat.prime_of_mem_primeFactors h₁,h₂⟩
  have hdiv := ((prodOK N A hfac).2.2 _ hn).mpr hs
  have hv : ∏ q ∈ A, q = (a*b)*(c*d) := by
    simp [A,hab,hac,had,hbc,hbd,hcd,mul_assoc]
  rw [hv] at hdiv
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv).trans (Nat.sub_le N p)
  have h₁ := (ht.2 p hp).2 a ha b hb hab
  have h₂ := (ht.2 p hp).2 c hc d hd hcd
  have h₃ : N < (a*b)*(c*d) := by
    rcases le_total (a*b) (c*d) with hl | hl
    · rw [pow_two] at h₁
      exact lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _ hl)
    · rw [pow_two] at h₂
      exact lt_of_lt_of_le h₂ (Nat.mul_le_mul_right _ hl)
  exact h₃.not_ge hle

def anchored (N j p : ℕ) : Prop :=
  pack N j {p} ∧ ∀ q ∈ label N p, ∃ r ∈ solos N j, q ∈ label N r

def escape (N j : ℕ) : Prop :=
  ∀ B ⊆ primePool N, B.card ≤ 15 → ∃ p, anchored N j p ∧ Disjoint (label N p) B

theorem select_rows {N j : ℕ} (h : escape N j) (n : ℕ) (hn : n ≤ 6) :
    ∃ T : Finset ℕ, T.card = n ∧ (∀ p ∈ T, anchored N j p) ∧
      ∀ p ∈ T, ∀ r ∈ T, ∀ q ∈ label N p, q ∈ label N r → p = r := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨T,ht,ha,hu⟩ := ih (by omega)
    let B := T.biUnion (label N)
    have hb : B.card ≤ 15 := by
      calc
        _ ≤ ∑ p ∈ T, (label N p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ T, 3 := Finset.sum_le_sum fun p hp =>
          rank_three (ha p hp).1 (Finset.mem_singleton_self p)
        _ ≤ 15 := by simp [ht]; omega
    have hs : B ⊆ primePool N := by
      intro q hq
      obtain ⟨p,_,hqp⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hd,hm⟩ := Finset.mem_filter.mp hqp
      exact univ_mem.mpr ⟨Nat.prime_of_mem_primeFactors hd,hm⟩
    obtain ⟨p,hp,hd⟩ := h B hs hb
    have hnot (q : ℕ) (hq : q ∈ label N p) (r : ℕ) (hr : r ∈ T) : q ∉ label N r :=
      fun hqr => Finset.disjoint_left.mp hd hq (Finset.mem_biUnion.mpr ⟨r,hr,hqr⟩)
    have hnew : p ∉ T := by
      intro hpt
      have hk := (hp.1.2 p (Finset.mem_singleton_self p)).1
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (label N p).card by omega)
      exact hnot q hq p hpt hq
    refine ⟨insert p T,by rw [Finset.card_insert_of_notMem hnew,ht],?_,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with e | hm
      · exact e.symm ▸ hp
      · exact ha r hm
    · intro x hx y hy q hqx hqy
      rcases Finset.mem_insert.mp hx with ex | hx' <;>
        rcases Finset.mem_insert.mp hy with ey | hy'
      · exact ex.trans ey.symm
      · subst x
        exact (hnot q hqx y hy' hqy).elim
      · subst y
        exact (hnot q hqy x hx' hqx).elim
      · exact hu _ hx' _ hy' q hqx hqy

/-- A bounded exceptional set is the only obstruction to this construction:
if every set of 15 labels can be avoided, the threshold is reached. -/
theorem escape_sufficient {N j : ℕ} (h : escape N j) : sufficient N j := by
  obtain ⟨T,ht,ha,hu⟩ := select_rows h 6 le_rfl
  have hpack : pack N j T := by
    exact ⟨fun p hp => (ha p hp).1.1 (Finset.mem_singleton_self p),
      fun p hp => (ha p hp).1.2 p (Finset.mem_singleton_self p)⟩
  have ho : overload N j T 1 = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [max_eq_left_iff,sub_nonpos,one_mul]
    unfold load
    apply Nat.cast_le.mpr
    by_cases h : (T.filter (fun p => q ∈ label N p)).Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨hpt,hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨r,hr,he⟩ := (ha p hpt).2 _ hq
      refine le_trans (Finset.card_le_one.mpr ?_)
        (Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,he⟩⟩)
      intro x hx y hy
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hy
      exact hu _ h₁ _ h₃ q h₂ h₄
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  exact ⟨T,hpack,1,by norm_num,by norm_num [ho,ht]⟩

theorem small_cover {N j : ℕ} {w : ℕ →₀ ℚ}
    (hw : allowed N w) (hl : energy N (activeRows N j) w < 2) :
    ∃ B ⊆ primePool N, B.card ≤ 15 ∧
      ∀ p, anchored N j p → ∃ q ∈ label N p, q ∈ B := by
  have hn : ¬escape N j := fun h => hl.not_ge (energy_ge_two _ _ (escape_sufficient h) w hw)
  unfold escape at hn
  push Not at hn
  obtain ⟨B,hs,hb,ht⟩ := hn
  exact ⟨B,hs,hb,fun p hp => Finset.not_disjoint_iff.mp (ht p hp)⟩

end Xinghan.Uniform
