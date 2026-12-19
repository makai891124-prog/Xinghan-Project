import MixedClip

namespace Xinghan.Mixed
open Finset Parity

variable {N j p : ℕ} {w : ℕ →₀ ℚ} {I : Pattern} {F : Finset Pattern} {m : Pattern → ℚ}

def outer (I : Pattern) (w : ℕ →₀ ℚ) :=
  (w.support.erase 1).filter fun d => ¬d.primeFactors ⊆ I

def clip (x : ℚ) := min 1 (30*|x|)

def covered (N j : ℕ) (I : Pattern) (d : ℕ) :=
  (hits N j I).filter fun p => d ∣ N-p

theorem exact_outer (hw : allowed N w) (hr : p ∈ activeRows N j) (I : Pattern) :
    residual N w p - readout w (projection N I p) =
      ∑ d ∈ (outer I w).filter (fun d => d ∣ N-p), w d := by
  rw [raw_value hr hw,readout,readout,sub_sub_sub_cancel_left,
    ← sum_sub_distrib,sum_filter,outer,sum_filter]
  apply sum_congr rfl
  intro d hd
  obtain ⟨_,sf,hf⟩ := hw.2 d (mem_erase.mp hd).2
  have e := (prodOK N d.primeFactors (fun r h => ⟨Nat.prime_of_mem_primeFactors h,
    hf r h⟩)).2.2 (N-p) (activeNZ N j p hr)
  rw [Nat.prod_primeFactors_of_squarefree sf] at e
  change d ∣ N-p ↔ d.primeFactors ⊆ lab N p at e
  by_cases h : d ∣ N-p <;> by_cases g : d.primeFactors ⊆ I <;>
    simp [projection,pulse,subset_inter_iff,← e,h,g]

theorem large_outer (D : Finset ℕ) (v : ℕ → ℚ)
    (h : 1 ≤ 30*|∑ d ∈ D, v d|) :
    1 ≤ ∑ d ∈ D, clip (v d) := by
  by_cases g : ∃ d ∈ D, 1 ≤ 30*|v d|
  · obtain ⟨d,hd,hv⟩ := g
    have e : clip (v d) = 1 := min_eq_left hv
    exact e.ge.trans (single_le_sum (f:=fun z => clip (v z))
      (fun _ _ => by unfold clip; positivity) hd)
  push Not at g
  have e (d) (hd : d ∈ D) : clip (v d) = 30*|v d| :=
    min_eq_right (g d hd).le
  rw [sum_congr rfl e,← mul_sum]
  exact h.trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num))

theorem outer_cost (hw : allowed N w) (j : ℕ) (I : Pattern) :
    ((spill N j I w).card : ℚ) ≤
      ∑ d ∈ outer I w, ((covered N j I d).card : ℚ) * clip (w d) := by
  have e : ((spill N j I w).card : ℚ) =
      ∑ p ∈ hits N j I,
       if 1 ≤ 30*|residual N w p-readout w (projection N I p)| then (1:ℚ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hc (d : ℕ) :
      ((covered N j I d).card : ℚ) * clip (w d) =
      ∑ p ∈ hits N j I, if d ∣ N-p then clip (w d) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [hc]
  rw [e,sum_comm (s:=outer I w)]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter,exact_outer hw (mem_filter.mp hp).1]
  split
  · exact large_outer _ w ‹_›
  · exact sum_nonneg fun _ _ => by unfold clip; positivity

theorem forced (h : Supply N j I F m) (hw : allowed N w)
    (he : energy N (activeRows N j) w < 2) :
    (∑ B ∈ F, m B) - 1800 <
      ∑ d ∈ outer I w, ((covered N j I d).card : ℚ) * clip (w d) := by
  linarith only [he,spill_cost h hw,outer_cost hw j I]

end Xinghan.Mixed
