import Frontier

namespace Xinghan.Mixed
open Finset Parity

/-- Evaluating this function on a projected label keeps exactly the terms
whose prime supports lie entirely in the projection. -/
def readout (w : ℕ →₀ ℚ) (A : Pattern) : ℚ :=
  1 - ∑ d ∈ w.support.erase 1, (-w d) * pulse d.primeFactors A

variable {N j : ℕ} {w : ℕ →₀ ℚ} {B I : Pattern}

theorem raw_value {p : ℕ} (hp : p ∈ activeRows N j) (hw : allowed N w) :
    residual N w p = readout w (lab N p) :=
  eval_support N _ (activeNZ _ _ p hp) w hw

theorem empty_value (hw : allowed N w) : readout w ∅ = 1 := by
  unfold readout
  rw [sub_eq_self]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨h,hh⟩ := mem_erase.mp hd
  have he : ¬d.primeFactors ⊆ (∅ : Pattern) := by
    intro he
    have hv := Nat.prod_primeFactors_of_squarefree (hw.2 d hh).2.1
    rw [Subset.antisymm he (empty_subset _),prod_empty] at hv
    exact h hv.symm
  simp [pulse,he]

theorem full_difference (hw : allowed N w) (hn : B.Nonempty)
    (hb : N < (∏ q ∈ B, q)^2) :
    ∑ A ∈ B.powerset, wave B A * readout w A = 0 := by
  simp only [readout,mul_sub,mul_one,mul_sum,sum_sub_distrib]
  have hm : ∑ A ∈ B.powerset, wave B A = 0 := by
    have u := delta B B ∅ (Subset.refl _)
    simpa [obs,Ne.symm hn.ne_empty] using u
  rw [hm,sum_comm,zero_sub,neg_eq_zero]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hv,hs,_⟩ := hw.2 d (mem_erase.mp hd).2
  have ne : d.primeFactors ≠ B := by
    intro e
    rw [← e,Nat.prod_primeFactors_of_squarefree hs] at hb
    exact hb.not_ge hv
  have hh : (∑ A ∈ B.powerset, wave B A * pulse d.primeFactors A) = 0 := by
    simpa [obs,sum_filter,pulse,ne] using delta B B d.primeFactors (Subset.refl _)
  calc
    _ = (-w d) * (∑ A ∈ B.powerset, wave B A * pulse d.primeFactors A) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by rw [hh,mul_zero]

def faces (B : Pattern) := B.powerset.erase ∅

theorem punctured (hw : allowed N w) (hn : B.Nonempty)
    (hb : N < (∏ q ∈ B, q)^2) :
    ∑ A ∈ faces B, wave B A * readout w A = -1 := by
  have h := full_difference hw hn hb
  rw [← add_sum_erase _ _ (show (∅ : Pattern) ∈ B.powerset by simp),
    empty_value hw,show wave B ∅ = 1 by simp [wave],mul_one] at h
  unfold faces
  linarith

theorem core_bound (hw : allowed N w) (hk : B.card = 3 ∨ B.card = 4)
    (hb : N < (∏ q ∈ B, q)^2) :
    1 ≤ 15 * ∑ A ∈ faces B, (readout w A)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (faces B) (wave B) (readout w)
  have hv : (∑ A ∈ faces B, (wave B A)^2) ≤ 15 := by
    have hv (A : Pattern) (ha : A ∈ faces B) : (wave B A)^2 = 1 := by
      rw [wave,ite_eq_left (mem_powerset.mp (mem_erase.mp ha).2),← pow_mul,
        mul_comm, pow_mul]
      norm_num
    rw [sum_congr rfl hv,sum_const,nsmul_eq_mul,mul_one,faces,
      card_erase_of_mem (show (∅ : Pattern) ∈ B.powerset by simp),card_powerset]
    rcases hk with h|h <;> norm_num [h]
  rw [punctured hw (card_pos.mp (by omega)) hb] at h
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_right hv (sum_nonneg (fun _ _ => sq_nonneg _)))

def projection (N : ℕ) (I : Pattern) (p : ℕ) := lab N p ∩ I

def hits (N j : ℕ) (I : Pattern) :=
  (activeRows N j).filter fun p => projection N I p ≠ ∅

def fiber (N j : ℕ) (I A : Pattern) :=
  (hits N j I).filter fun p => projection N I p = A

def innerEnergy (N j : ℕ) (I : Pattern) (w : ℕ →₀ ℚ) :=
  ∑ p ∈ hits N j I, (readout w (projection N I p))^2

def hiddenEnergy (N j : ℕ) (I : Pattern) (w : ℕ →₀ ℚ) :=
  ∑ p ∈ hits N j I, (residual N w p - readout w (projection N I p))^2

theorem fiber_sum (N j : ℕ) (I : Pattern) (w : ℕ →₀ ℚ) :
    (∑ A ∈ I.powerset, ((fiber N j I A).card : ℚ) * (readout w A)^2) =
    innerEnergy N j I w := by
  have h (A : Pattern) :
      ((fiber N j I A).card : ℚ) * (readout w A)^2 =
        ∑ p ∈ hits N j I, if projection N I p = A then (readout w A)^2 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_powerset.mpr (show projection N I p ⊆ I from inter_subset_right))]

end Xinghan.Mixed
