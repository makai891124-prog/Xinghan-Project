import PairShadow

namespace Xinghan.Orbit
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

noncomputable def failed (B : ℕ) := (range B).filter (fun x => ¬Route 6 x)

theorem add_band (B : ℕ) :
    (failed (2*B)).card ≤ (failed B).card + (exceptions B).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨u,h⟩ := mem_filter.mp hx
  rw [mem_range] at u
  rcases lt_or_ge x B with l|l
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,u⟩,h⟩)

theorem dyadic (h : ∀ k, Plenty k) :
    ∃ K : ℕ, ∀ n : ℕ, (failed (2^n)).card * n^3 ≤ K * 2^n := by
  obtain ⟨M,g⟩ := eventually_atTop.1 (six h 3)
  let K := (M+20)^3
  refine ⟨K,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < M+20
    · have u : (failed (2^(n+1))).card ≤ 2^(n+1) :=
        (card_le_card (filter_subset _ _)).trans (by rw [card_range])
      have k : (n+1)^3 ≤ K := Nat.pow_le_pow_left (by omega : n+1 ≤ M+20) _
      exact (Nat.mul_le_mul u k).trans (by rw [mul_comm])
    have hj := g (2^n) (by have := Nat.lt_two_pow_self (n:=n);omega)
    rw [Nat.log_pow (by decide)] at hj
    have h₁ := Nat.mul_le_mul_right (n^3) (add_band (2^n))
    rw [add_mul] at h₁
    have hk : 3 ≤ K := le_trans (by decide : 3 ≤ 20^3)
      (Nat.pow_le_pow_left (by omega : 20 ≤ M+20) _)
    have h₂ := Nat.mul_le_mul_right (2^n) hk
    have hx : 2*(n+1)^3 ≤ 3*n^3 := by
      have v := Nat.pow_le_pow_left (by omega : 10*(n+1) ≤ 11*n) 3
      rw [mul_pow,mul_pow] at v
      omega
    have h₃ := Nat.mul_le_mul_left (failed (2*2^n)).card hx
    rw [pow_succ',← mul_assoc]
    linarith only [h₁,ih,hj,h₂,h₃]

theorem seed_plenty (h : ∀ k, Plenty k) : Seed := by
  obtain ⟨K,hK⟩ := dyadic h
  unfold Seed
  filter_upwards [eventually_ge_atTop (2^(6144000*K))] with m hm
  let n := Nat.log 2 m + 1
  have hm0 : 0 < m := (by positivity : 0 < 2^(6144000*K)).trans_le hm
  have L : m < 2^n := Nat.lt_pow_succ_log_self (by decide) _
  have H : 2^n ≤ 2*m := by
    dsimp [n]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hm0.ne')
  have hn : 6144000*K < n := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hm)
  have hn0 : 0 < n := by omega
  have hj : (failed m).card * n^3 ≤ K*(2*m) := by
    have s : failed m ⊆ failed (2^n) :=
      filter_subset_filter _ (range_mono L.le)
    exact le_trans (Nat.mul_le_mul_right _ (card_le_card s))
      ((hK n).trans (Nat.mul_le_mul_left K H))
  have hv : 3072000 * (failed m).card * n^2 < m := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
    linarith only [Nat.mul_lt_mul_of_pos_left hn hm0,hj]
  have hm' : (0:ℝ) < 2*(m:ℝ) := by positivity
  have hp : ((2*m:ℕ):ℝ) ≤ (2:ℝ)^(2*n) := by
    have : 2*m ≤ 2^(2*n) := by
      refine (Nat.mul_le_mul_left 2 L.le).trans ?_
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hpos : 1 < ((2*m:ℕ):ℝ) := by exact_mod_cast (show 1 < 2*m by omega)
  have hlog := Real.log_pos hpos
  have hu : Real.log ((2*m:ℕ):ℝ) ≤ 2*(n:ℝ) := by
    have v := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at v
    push_cast at v ⊢
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change 2*((failed m).card:ℝ) < margin (2*m)
  unfold margin
  rw [lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hu 2) (by positivity)) ?_
  have hg : (3072000:ℝ) * ((failed m).card:ℝ) * (n:ℝ)^2 < m := by exact_mod_cast hv
  push_cast
  linarith

theorem cut_estimate (h : ∀ k, Plenty k) (g : FewBound) {θ : ℝ}
    (hθ : (83/641:ℝ) < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ∀ (r : ℕ) (S : Finset ℕ), Cut r S →
      ((S ∩ range (X+1)).card : ℝ) ≤ K * (X:ℝ)^θ :=
  every_cut (seed_plenty h) g hθ

end Xinghan.Orbit

