import ExactParity
import CubeTail

namespace Xinghan.Parity
open Finset

/-- Completion of squares for any signed combination, with the full residual. -/
theorem exact_gap (N j : ℕ) (hn : 0 < N) (F : Finset Pattern) (t : Pattern → ℚ)
    (hok : wavesOK N F) (hy : valid N j (mix F t))
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    energy N (activeRows N j) w = 2 * (-(∑ D ∈ F, t D)) - loss N j F t +
      ∑ p ∈ activeRows N j, (residual N w p - liftCharge N j (mix F t) p)^2 := by
  obtain ⟨hz,hm⟩ := parity_dual N j hn F t hok hy
  let z := liftCharge N j (mix F t)
  have e : dualScore N j z = 2 * mass N j z - power N j z := by
    simpa using rescaleScore N j z 1
  rw [dualGap N j w hw _ hz,e]
  unfold z
  rw [hm,power_lift]
  rfl

theorem obstruction_iff (N j : ℕ) (hn : 0 < N) :
    obstruction N j ↔ ¬ ratioSafe N j := by
  rw [complete N j hn,ratio_iff N j hn]
  obtain ⟨w,z,hw,hz,he,hmin,_⟩ := strongDual N j hn
  constructor
  · intro h hr
    have ht := h w hw
    rw [he] at ht
    exact (hr z hz).not_ge ht
  · intro h v hv
    by_contra! hl
    apply h
    intro y hy
    have e := dualGap N j v hv y hy
    have nn := sum_nonneg (s:=activeRows N j) (f:=fun p => (residual N v p-y p)^2)
      (fun _ _ => sq_nonneg _)
    linarith

/-- Exact quantifier transfer for the negation of the frozen window target.
No assertion of eventual solvability of the disjunction is made. -/
theorem frontier : ¬ Prepared ↔
    ∃ j : ℕ, 3 ≤ j ∧ ∃ K : ℕ, ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m →
      4 ∣ 2*m → Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) →
      (∃ k, PrimeStep.Fall m k ∧ 2*m ≤ j*(m-k)) ∨ obstruction (2*m) j := by
  rw [jointReduction]
  unfold graphTarget
  constructor
  · intro hn
    push Not at hn
    obtain ⟨j,hj,K,hbad⟩ := hn
    refine ⟨j,hj,K,fun m hm hk hn h4 hs hg => ?_⟩
    by_cases hf : shortFalls m j
    · exact Or.inr ((obstruction_iff _ _ (by omega)).mpr (hbad m hm hk hn h4 hs hg hf))
    · unfold shortFalls at hf
      push Not at hf
      exact Or.inl hf
  · rintro ⟨j,hj,K,hbad⟩ h
    obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := h j hj K
    rcases hbad m hm hk hn h4 hs hg with ⟨k,hu,hv⟩ | ho
    · exact (hf k hu).not_ge hv
    · exact (obstruction_iff _ _ (by omega)).mp ho hr

/-- Any fixed window admitting sufficiently many thin rows relative
to its missing singletons forces a refutation. -/
theorem supply_suffices (j K : ℕ) (hj : 3 ≤ j)
    (supply : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      ∃ (T : Finset ℕ) (L : ℕ), Uniform.pack (2*m) j T ∧ 0 < L ∧ L^6 ≤ 2*m ∧
        1 + (4 + (Uniform.missing (2*m) j T).card) * (2*m/L) < T.card) :
    ¬ Prepared := by
  refine frontier.mpr ⟨j,hj,K,fun m hm hk hn h4 hs hg => ?_⟩
  by_cases hf : shortFalls m j
  · obtain ⟨T,L,ht,hl,hL,hc⟩ := supply m hm hk hn h4 hs hg hf
    apply Or.inr
    refine (complete _ _ (by omega)).mpr fun w hw => ?_
    by_contra! he
    exact hc.not_ge (Uniform.gap_bound ht hl hL hw he)
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.Parity
