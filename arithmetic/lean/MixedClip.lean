import MixedMass

namespace Xinghan.Mixed
open Finset Parity

variable {N j : ℕ} {w : ℕ →₀ ℚ} {B I : Pattern} {F : Finset Pattern} {m : Pattern → ℚ}

def flag (x : ℚ) := if 1 ≤ 15*|x| then (1:ℚ) else 0

theorem large_face (hw : allowed N w) (hk : B.card = 3 ∨ B.card = 4)
    (hb : N < (∏ q ∈ B, q)^2) :
    1 ≤ ∑ A ∈ faces B, (flag (readout w A))^2 := by
  by_cases h : ∃ A ∈ faces B, 1 ≤ 15*|readout w A|
  · obtain ⟨A,hA,hf⟩ := h
    have e : flag (readout w A) ^ 2 = 1 := by simp [flag,hf]
    exact e.ge.trans (single_le_sum (f:=fun T => (flag (readout w T))^2)
      (fun _ _ => sq_nonneg _) hA)
  push Not at h
  have hc : 0 < (faces B).card ∧ (faces B).card ≤ 15 := by
    rw [faces,card_erase_of_mem (show (∅ : Pattern) ∈ B.powerset by simp),card_powerset]
    rcases hk with h|h <;> norm_num [h]
  have u : (∑ A ∈ faces B, (readout w A)^2) < ∑ _A ∈ faces B, (1/225:ℚ) := by
    refine sum_lt_sum_of_nonempty (card_pos.mp hc.1) fun A ha => ?_
    have he : |readout w A| < 1/15 := by linarith only [h A ha]
    have hs := pow_lt_pow_left₀ he (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hs
    linarith only [hs]
  rw [sum_const,nsmul_eq_mul] at u
  have hu : ((faces B).card : ℚ) ≤ 15 := by exact_mod_cast hc.2
  linarith only [u,hu,core_bound hw hk hb]

def loud (N j : ℕ) (I : Pattern) (w : ℕ →₀ ℚ) :=
  (hits N j I).filter fun p => 1 ≤ 15*|readout w (projection N I p)|

def spill (N j : ℕ) (I : Pattern) (w : ℕ →₀ ℚ) :=
  (hits N j I).filter fun p => 1 ≤ 30*|residual N w p - readout w (projection N I p)|

theorem large_count (h : Supply N j I F m) (hw : allowed N w) :
    (∑ B ∈ F, m B) ≤ ((loud N j I w).card : ℚ) := by
  have u := charge h (fun A => flag (readout w A))
  apply le_trans _ (u.trans ?_)
  · apply sum_le_sum
    intro B hb
    rw [← mul_one (m B)]
    have hs := h.shape B hb
    simpa using mul_le_mul_of_nonneg_left (large_face hw hs.2.1 hs.2.2) (h.pos B hb)
  · let f := fun A => flag (readout w A)^2
    have he : (∑ A ∈ I.powerset, ((fiber N j I A).card : ℚ) * f A) =
        ∑ p ∈ hits N j I, f (projection N I p) := by
      have hA (A : Pattern) : ((fiber N j I A).card : ℚ) * f A =
          ∑ p ∈ hits N j I, if projection N I p = A then f A else 0 := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        rfl
      simp_rw [hA]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_ite_eq,ite_eq_left (mem_powerset.mpr (show projection N I p ⊆ I
        from inter_subset_right))]
    apply le_of_eq
    refine he.trans ?_
    unfold loud
    rw [← mul_one (((hits N j I).filter _).card : ℚ),← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro p _
    unfold f flag
    split <;> simp

theorem spill_cost (h : Supply N j I F m) (hw : allowed N w) :
    (∑ B ∈ F, m B) ≤
      900 * energy N (activeRows N j) w + ((spill N j I w).card : ℚ) := by
  have hm : energy N (hits N j I) w ≤ energy N (activeRows N j) w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  refine (large_count h hw).trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℚ) ≤ 900)) le_rfl))
  let S := hits N j I
  have c (P : ℕ → Prop) [DecidablePred P] :
      ((S.filter P).card : ℚ) = ∑ p ∈ S, if P p then (1:ℚ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  unfold loud spill
  rw [c,c,energy,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  let a := readout w (projection N I p)
  let b := residual N w p
  change (if 1 ≤ 15*|a| then (1:ℚ) else 0) ≤
    900 * b^2 + if 1 ≤ 30*|b-a| then 1 else 0
  split_ifs with hb hs hs
  · linarith only [sq_nonneg b]
  · have u : (1:ℚ) ≤ 30*|b| := by
      have v := abs_add_le b (a-b)
      rw [add_sub_cancel,abs_sub_comm a b] at v
      linarith only [v,hb,hs]
    have g := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1) u 2
    rw [mul_pow,sq_abs] at g
    linarith only [g]
  · positivity
  · positivity

end Xinghan.Mixed
