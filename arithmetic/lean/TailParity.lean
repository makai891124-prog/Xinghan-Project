import ParityThree

namespace Xinghan.Uniform
open ArithmeticFunction

/-- Closed-form majorant for the mass of prime cube divisors above L.
The sum may run over all integers rather than only prime bases. -/
theorem cube_sum_le (N L : ℕ) (hL : 0 < L) (hle : L ≤ N) :
    (∑ q ∈ Finset.Icc (L+1) N, (N:ℚ)/(q:ℚ)^3) ≤ (N:ℚ)/(2*(L:ℚ)^2) := by
  have step (b : ℕ) (hb : L ≤ b) :
      (N:ℚ)/((b:ℚ)+1)^3 + (N:ℚ)/(2*((b:ℚ)+1)^2) ≤ (N:ℚ)/(2*(b:ℚ)^2) := by
    have hb' : (0:ℚ) < b := by exact_mod_cast hL.trans_le hb
    field_simp
    nlinarith only [show (0:ℚ) ≤ N by positivity,
      show (0:ℚ) ≤ (N:ℚ)*(b:ℚ) by positivity]
  have aux (b : ℕ) (hb : L ≤ b) :
      (∑ q ∈ Finset.Icc (L+1) b, (N:ℚ)/(q:ℚ)^3) + (N:ℚ)/(2*(b:ℚ)^2) ≤
        (N:ℚ)/(2*(L:ℚ)^2) := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ hb)]
      push_cast
      linarith only [step b hb,ih]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (aux N hle)

theorem div_load {N j : ℕ} {T : Finset ℕ} (ht : pack N j T)
    (d : ℕ) (hd : 0 < d) :
    (((T.filter (fun p => d ∣ N-p)).card):ℚ) ≤ (N:ℚ)/d := by
  let U := T.filter (fun p => d ∣ N-p)
  have data (p : ℕ) (hp : p ∈ U) :
      (N-p)/d * d = N-p ∧ p < N := by
    obtain ⟨htp,hq⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.div_mul_cancel hq,Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp (ht.1 htp)).1).1⟩
  have hu : U.card ≤ (Finset.Icc 1 (N/d)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (N-p)/d) ?_ ?_
    · intro p hp
      obtain ⟨he,hn⟩ := data p hp
      refine Finset.mem_Icc.mpr ⟨?_,Nat.div_le_div_right (Nat.sub_le _ _)⟩
      by_contra! hz
      rw [show (N-p)/d = 0 from Nat.lt_one_iff.mp hz,zero_mul] at he
      omega
    · intro p hp r hr he
      have h₁ := data p hp
      have h₂ := data r hr
      have he' : (N-p)/d*d = (N-r)/d*d := congrArg (fun a => a*d) he
      omega
  have hc : U.card ≤ N/d := by simpa using hu
  change (U.card:ℚ) ≤ _
  rw [le_div_iff₀ (by positivity : (0:ℚ)<d)]
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc

def plus (N : ℕ) (T : Finset ℕ) := T.filter (fun p => liouville (N-p) = 1)
def minus (N : ℕ) (T : Finset ℕ) := T.filter (fun p => liouville (N-p) = -1)

theorem even_exceptions {N j L : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T)
    (h0 : 0 < L) (hL : L^6 ≤ N) :
    ((plus N T).card:ℚ) ≤ (N:ℚ)/(2*(L:ℚ)^2) := by
  let B := Finset.Icc (L+1) N
  let V (q : ℕ) := T.filter (fun p => q^3 ∣ N-p)
  have hs : plus N T ⊆ B.biUnion V := by
    intro p hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,x,y,hx,_,_,hxy⟩ := (liouville_test hj hn ht hm).mp he
    have hxN := Nat.le_of_dvd (Nat.pos_of_ne_zero (activeNZ N j p (ht.1 hm)))
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hx).1)
    exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_Icc.mpr
      ⟨label_floor ht hL hm hx,hxN.trans (Nat.sub_le _ _)⟩,Finset.mem_filter.mpr ⟨hm,y,hxy⟩⟩
  calc
    _ ≤ (↑(∑ q ∈ B, (V q).card):ℚ) := by
      exact_mod_cast (Finset.card_le_card hs).trans Finset.card_biUnion_le
    _ ≤ ∑ q ∈ B, (N:ℚ)/(q:ℚ)^3 := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have h₁ : 0 < q := (Nat.succ_pos L).trans_le (Finset.mem_Icc.mp hq).1
      rw [← Nat.cast_pow]
      exact div_load ht (q^3) (by positivity)
    _ ≤ _ := cube_sum_le N L h0 ((Nat.le_self_pow (by decide) L).trans hL)

theorem odd_floor {N j L : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T)
    (h0 : 0 < L) (hL : L^6 ≤ N) :
    (T.card:ℚ) - (N:ℚ)/(2*(L:ℚ)^2) ≤ ((minus N T).card:ℚ) := by
  have hs : T ⊆ plus N T ∪ minus N T := by
    intro p hp
    have he := liouville_apply (activeNZ N j p (ht.1 hp))
    rcases factor_parity hj hn ht hp with h | ⟨h,_⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,by rw [he,h]; norm_num⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,by rw [he,h]; norm_num⟩)
  have hv : (T.card:ℚ) ≤ ((plus N T).card:ℚ) + ((minus N T).card:ℚ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  linarith only [even_exceptions hj hn ht h0 hL,hv]

/-- Labels used on mixed rows but absent from every singleton row. -/
def missing (N j : ℕ) (T : Finset ℕ) :=
  (T.biUnion (label N)).filter (fun q => ∀ r ∈ solos N j, q ∉ label N r)

/-- If a candidate beats the threshold, its thin rows cannot be abundant
unless the single-label observations have many gaps. -/
theorem gap_bound {N j L : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}
    (ht : pack N j T) (h0 : 0 < L) (hL : L^6 ≤ N)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    T.card ≤ 1 + (4 + (missing N j T).card) * (N/L) := by
  let U (q : ℕ) := T.filter (fun p => q ∈ label N p)
  let B := (missing N j T).biUnion U
  let R := T \ B
  have hs : R ⊆ T := Finset.sdiff_subset
  have hr : pack N j R := ⟨hs.trans ht.1,fun _ hp => ht.2 _ (hs hp)⟩
  have hc : ∀ p ∈ R, ∀ q ∈ label N p, ∃ r ∈ solos N j, q ∈ label N r := by
    intro p hp q hq
    obtain ⟨hpt,hpn⟩ := Finset.mem_sdiff.mp hp
    by_contra! h
    exact hpn (Finset.mem_biUnion.mpr
      ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p,hpt,hq⟩,h⟩,
        Finset.mem_filter.mpr ⟨hpt,hq⟩⟩)
  have hk : R.card < 2 + 4 * (N/L) := by
    by_contra! h
    exact he.not_ge (energy_ge_two N j (sparse_coverage hr h0 hL hc h) w hw)
  have hb : B.card ≤ (missing N j T).card * (N/L) := by
    calc
      _ ≤ ∑ q ∈ missing N j T, (U q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ missing N j T, N/L := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hq : ((U q).card : ℚ) ≤ ((N/L : ℕ) : ℚ) := load_cap ht h0 hL q
        exact_mod_cast hq
      _ = _ := by simp
  have hs' : T ⊆ R ∪ B := by
    intro p hp
    by_cases h : p ∈ B
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
  have := (Finset.card_le_card hs').trans (Finset.card_union_le _ _)
  rw [Nat.add_mul]
  omega

theorem odd_or_missing {N j L : ℕ} {T : Finset ℕ} {w : ℕ →₀ ℚ}
    (ht : pack N j T) (h0 : 0 < L) (hL : L^6 ≤ N)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) (H : ℕ) :
    (minus N T).card ≤ 1 + (4+H)*(N/L) ∨ H < (missing N j T).card := by
  rcases lt_or_ge H (missing N j T).card with h | h
  · exact Or.inr h
  · refine Or.inl ((Finset.card_le_card (show minus N T ⊆ T from Finset.filter_subset _ _)).trans ?_)
    exact (gap_bound ht h0 hL hw he).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)) _)

theorem certificate_gap {N j L : ℕ} {T : Finset ℕ}
    (hj : 3 ≤ j) (hn : j^3 < N) (ht : pack N j T)
    (h0 : 0 < L) (hL : L^6 ≤ N) (h : certificate N j) (H : ℕ) :
    (T.card:ℚ) - (N:ℚ)/(2*(L:ℚ)^2) ≤ ((minus N T).card:ℚ) ∧
    ((minus N T).card ≤ 1 + (4+H)*(N/L) ∨ H < (missing N j T).card) := by
  obtain ⟨w,hw,he⟩ := h
  rw [energyCut N j w hw, split_cast N j hj hn] at he
  have ha : (0 : ℚ) ≤ ((windows N j).filter (fun p => (N-p).Prime)).card := by positivity
  have he' : energy N (activeRows N j) w < 2 := by linarith only [ha,he]
  exact ⟨odd_floor hj hn ht h0 hL,odd_or_missing ht h0 hL hw he' H⟩

end Xinghan.Uniform
