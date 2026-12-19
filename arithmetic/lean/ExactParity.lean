import Parity

open Finset
namespace Xinghan.Parity

def absent (N : ℕ) := (primePool N).powerset.filter fun D => N < (∏ p ∈ D,p)^2

theorem absent_ok (N : ℕ) : wavesOK N (absent N) := by
  intro D hd
  exact ⟨mem_powerset.mp (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩

/-- A dual disturbance on actual rows lifts to a superposition of
over-budget parity waves. Contributions on unobserved cells must cancel. -/
theorem represent (N j : ℕ) (hn : 0 < N) (g : Pattern → ℚ)
    (hz : admissibleDual N j (fun p => g (lab N p))) :
    ∃ t : Pattern → ℚ, ∀ A ∈ (primePool N).powerset, A ≠ ∅ →
      mix (absent N) t A = freq N j A * g A := by
  let I := primePool N
  let y := fun A => freq N j A * g A
  let t := fun D : Pattern => (-1:ℚ)^D.card * obs I.powerset y D
  have vanish (C : Pattern) (hc : C ⊆ I) (hne : C ≠ ∅) (hcost : (∏ r ∈ C,r)^2 ≤ N) :
      obs I.powerset y C = 0 := by
    have hp : ∀ p ∈ C, Nat.Prime p ∧ p^3 ≤ N := fun p h => univ_mem.mp (hc h)
    obtain ⟨sf,hf,he⟩ := prodOK N C hp
    have hd := prodNotOne C (fun p h => (hp p h).1) (nonempty_iff_ne_empty.mpr hne)
    have e := (dualColumns N j hn _).mp hz _ hd ⟨hcost,sf,hf⟩
    calc
      _ = ∑ p ∈ activeRows N j, if C ⊆ lab N p then g (lab N p) else 0 := by
        rw [lump N j (fun A => if C ⊆ A then g A else 0)]
        simp [obs,I,y,sum_filter]
      _ = 0 := by
        refine Eq.trans (sum_congr rfl fun p hp => ?_) e
        have hi : (∏ q ∈ C,q) ∣ N-p ↔ C ⊆ lab N p := he _ (activeNZ N j p hp)
        by_cases a : C ⊆ lab N p
        · rw [ite_eq_left a,ite_eq_left (hi.mpr a)]
        · rw [ite_eq_right a,ite_eq_right (mt hi.mp a)]
  refine ⟨t,fun A hA hne => ?_⟩
  change mix (absent N) t A = y A
  rw [mobius I y A (mem_powerset.mp hA)]
  refine sum_subset (filter_subset _ _) fun D hd hnD => ?_
  by_cases h : D = ∅
  · simp [wave,h,hne]
  have hc : (∏ p ∈ D,p)^2 ≤ N :=
    le_of_not_gt fun r => hnD (mem_filter.mpr ⟨hd,r⟩)
  simp [t,vanish D (mem_powerset.mp hd) h hc]

theorem reconstruct (N j : ℕ) (hn : 0 < N)
    (w : ℕ →₀ ℚ) (hw : allowed N w) (hz : admissibleDual N j (residual N w)) :
    ∃ t : Pattern → ℚ, valid N j (mix (absent N) t) ∧
      ∀ p ∈ activeRows N j, liftCharge N j (mix (absent N) t) p = residual N w p := by
  obtain ⟨c,hc⟩ := compressRows N (activeRows N j) (activeNZ N j) w hw
  let g := fun A : Pattern => 1 - ∑ B ∈ cheap N (activeRows N j), c B * pulse B A
  have hg : admissibleDual N j (fun p => g (lab N p)) := by
    intro v hv
    refine Eq.trans (sum_congr rfl fun p hp => ?_) (hz v hv)
    exact congrArg (fun u : ℚ => u * ((∑ d ∈ (N-p).divisors,v d)-1)) (hc p hp).symm
  obtain ⟨t,ht⟩ := represent N j hn g hg
  refine ⟨t,fun A ha hne hzero => by rw [ht A ha hne,hzero,zero_mul],fun p hp => ?_⟩
  have hpos : 0 < freq N j (lab N p) := by
    unfold freq
    exact_mod_cast card_pos.mpr (show ((activeRows N j).filter (fun r => lab N r = lab N p)).Nonempty from
      ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)
  unfold liftCharge
  rw [ht _ (mem_powerset.mpr (inside N p)) (mem_filter.mp hp).2,
    mul_div_cancel_left₀ _ hpos.ne']
  exact (hc p hp).symm

/-- Exact parity characterization. A threshold statement, with no
hypothesis on a density, a rank, or the number of distinct patterns. -/
theorem complete (N j : ℕ) (hn : 0 < N) :
    obstruction N j ↔ ∀ w, allowed N w → 2 ≤ energy N (activeRows N j) w := by
  refine ⟨excludes N j hn, ?_⟩
  intro h
  obtain ⟨w,hw,hz⟩ := optimalResidual N j hn
  obtain ⟨t,hy,ht⟩ := reconstruct N j hn w hw hz
  let F := absent N
  let z := liftCharge N j (mix F t)
  obtain ⟨hd,hm⟩ := parity_dual N j hn F t (absent_ok N) hy
  have he : energy N (activeRows N j) w = loss N j F t := by
    have e : power N j z = loss N j F t := power_lift N j _
    rw [← e]
    exact sum_congr rfl fun p hp => congrArg (· ^ 2) (ht p hp).symm
  have hl : 2 ≤ loss N j F t := he ▸ h w hw
  have hv : loss N j F t = -(∑ D ∈ F,t D) := by
    rw [← he,← hm]
    have e := hd w hw
    simp only [mul_sub,mul_one,sum_sub_distrib] at e
    refine Eq.trans (sum_congr rfl fun p hp => ?_) (sub_eq_zero.mp e)
    rw [ht p hp,sq]
    rfl
  refine ⟨F,t,absent_ok N,hy,by linarith,?_⟩
  rw [← neg_sq (∑ D ∈ F,t D),← hv]
  nlinarith

end Xinghan.Parity
