import MixedCore

namespace Xinghan.Mixed
open Finset Parity

variable {N j : ℕ} {w : ℕ →₀ ℚ} {I : Pattern} {F : Finset Pattern} {m : Pattern → ℚ}

structure Supply (N j : ℕ) (I : Pattern) (F : Finset Pattern)
    (m : Pattern → ℚ) : Prop where
  shape : ∀ B ∈ F, B ⊆ I ∧ (B.card = 3 ∨ B.card = 4) ∧ N < (∏ q ∈ B, q)^2
  pos : ∀ B ∈ F, 0 ≤ m B
  pay : ∀ A ∈ I.powerset,
    (∑ B ∈ F.filter (fun B => A ∈ faces B), m B) ≤ ((fiber N j I A).card:ℚ)

theorem charge (h : Supply N j I F m) (v : Pattern → ℚ) :
    (∑ B ∈ F, m B * (∑ A ∈ faces B, (v A)^2)) ≤
    ∑ A ∈ I.powerset, ((fiber N j I A).card:ℚ) * (v A)^2 := by
  calc
    _ = ∑ B ∈ F, ∑ A ∈ I.powerset, if A ∈ faces B then m B * (v A)^2 else 0 := by
      refine sum_congr rfl fun B hb => ?_
      have hs : faces B ⊆ I.powerset := by
        intro A ha
        exact mem_powerset.mpr ((mem_powerset.mp (mem_erase.mp ha).2).trans (h.shape B hb).1)
      rw [mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun A ha => ?_
      rw [← sum_filter,← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.pay A ha) (sq_nonneg _)

theorem projection_floor (h : Supply N j I F m) (hw : allowed N w) :
    (∑ B ∈ F, m B) ≤ 15 * innerEnergy N j I w := by
  rw [← fiber_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge h (readout w)) (by norm_num : (0:ℚ) ≤ 15))
  rw [mul_sum]
  refine sum_le_sum fun B hb => ?_
  have u := h.shape B hb
  have y := mul_le_mul_of_nonneg_left (core_bound hw u.2.1 u.2.2) (h.pos B hb)
  rwa [mul_one,mul_left_comm] at y

/-- Only hits count. Thus the floor cannot come from the trivial contribution
of rows whose projected label is empty. -/
theorem force_hidden (h : Supply N j I F m) (hw : allowed N w) :
    (∑ B ∈ F, m B) ≤
      30 * (energy N (activeRows N j) w + hiddenEnergy N j I w) := by
  have hm : energy N (hits N j I) w ≤ energy N (activeRows N j) w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hb : innerEnergy N j I w ≤
      2 * (energy N (hits N j I) w + hiddenEnergy N j I w) := by
    unfold innerEnergy energy hiddenEnergy
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun p _ => ?_
    change (readout w (projection N I p))^2 ≤
      2*((residual N w p)^2 + (residual N w p-readout w (projection N I p))^2)
    linarith only [sq_nonneg (2*residual N w p-readout w (projection N I p))]
  linarith only [projection_floor h hw,hm,hb]

theorem pure_bound (h : Supply N j I F m) (hw : allowed N w)
    (hp : ∀ d ∈ w.support, d.primeFactors ⊆ I) :
    (∑ B ∈ F, m B) ≤ 15 * energy N (hits N j I) w := by
  have he : innerEnergy N j I w = energy N (hits N j I) w := by
    refine sum_congr rfl fun p hpt => ?_
    have hh := raw_value (mem_filter.mp hpt).1 hw
    have hv : readout w (projection N I p) = readout w (lab N p) := by
      unfold readout
      congr 1
      refine sum_congr rfl fun d hd => ?_
      simp [projection,pulse,subset_inter_iff,hp d (mem_erase.mp hd).2]
    rw [hv,← hh]
    rfl
  exact he ▸ projection_floor h hw

theorem gap (h : Supply N j I F m) (hw : allowed N w)
    (he : energy N (activeRows N j) w < 2) :
    (∑ B ∈ F, m B) - 60 < 30 * hiddenEnergy N j I w := by
  linarith only [he,force_hidden h hw]

theorem uniform (j K : ℕ) (hj : 3 ≤ j)
    (h : ∀ r : ℕ, 2 < r → K ≤ 2*r → j^3 < 2*r → 4 ∣ 2*r →
       Real.exp 10 < ((2*r:ℕ):ℝ) → LocalGRH (2*r) → shortFalls r j →
       ∀ w, allowed (2*r) w →
       ∃ I F m, Supply (2*r) j I F m ∧
         60 + 30 * hiddenEnergy (2*r) j I w ≤ (∑ B ∈ F, m B)) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨r,hr,hk,hn,h4,hsize,hg,hf,hs⟩ := g j hj K
  apply (obstruction_iff (2*r) j (by omega)).mp _ hs
  apply (complete _ _ (by omega)).mpr
  intro w hw
  obtain ⟨I,F,m,hm,hh⟩ := h r hr hk hn h4 hsize hg hf w hw
  by_contra! ht
  linarith only [hh,gap hm hw ht]

end Xinghan.Mixed
