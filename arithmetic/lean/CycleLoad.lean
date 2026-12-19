import MixedCore

namespace Xinghan.CycleLoad
open Parity Finset Mixed

variable {N j : ℕ} {w : ℕ →₀ ℚ} {B : Pattern}

theorem all_faces (hw : allowed N w) (hn : B.Nonempty)
    (hb : N < (∏ q ∈ B, q)^2) :
    1 ≤ ((faces B).card : ℚ) * ∑ A ∈ faces B, (readout w A)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (faces B) (wave B) (readout w)
  have hv (A : Pattern) (ha : A ∈ faces B) : (wave B A)^2 = 1 := by
    rw [wave,ite_eq_left (mem_powerset.mp (mem_erase.mp ha).2),← pow_mul,
      mul_comm, pow_mul]
    norm_num
  rw [sum_congr rfl hv,sum_const,nsmul_eq_mul,mul_one,punctured hw hn hb] at h
  norm_num at h
  exact h

variable {ι : Type*}
def visits (I : Finset ι) (D : ι → Pattern) (A : Pattern) : ℕ :=
  (I.filter (fun i => A ∈ faces (D i))).card

def gated (R : Finset Pattern) (m : Pattern → ℚ) (F : ℚ) (w : ℕ →₀ ℚ) :=
  ∑ A ∈ R, (if F ≤ m A then m A else 0) * (readout w A)^2

/-- Reuse of one physical observation is charged once per visiting cube.
Applies to arbitrary weighted histograms and arbitrary cube sizes. -/
theorem gate {I : Finset ι} {D : ι → Pattern} {R : Finset Pattern}
    {m : Pattern → ℚ} {F K C : ℚ}
    (hw : allowed N w) (hK : 0 ≤ K)
    (hd : ∀ i ∈ I, (D i).Nonempty ∧ N < (∏ q ∈ D i, q)^2)
    (hs : ∀ i ∈ I, faces (D i) ⊆ R)
    (hk : ∀ i ∈ I, ((faces (D i)).card : ℚ) ≤ K)
    (hc : ∀ A ∈ R, (visits I D A : ℚ) ≤ C * (if F ≤ m A then m A else 0)) :
    (I.card : ℚ) ≤ K*C*gated R m F w := by
  classical
  let f := fun A => (readout w A)^2
  have heq : (∑ i ∈ I, ∑ A ∈ faces (D i), f A) =
      ∑ A ∈ R, (visits I D A : ℚ)*f A := by
    calc
      _ = ∑ i ∈ I, ∑ A ∈ R, if A ∈ faces (D i) then f A else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hs i hi)]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun A _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        rfl
  calc
    _ = ∑ _i ∈ I, (1:ℚ) := by simp
    _ ≤ ∑ i ∈ I, K * ∑ A ∈ faces (D i), f A := by
      refine sum_le_sum fun i hi => ?_
      have h := hd i hi
      exact (all_faces hw h.1 h.2).trans
        (mul_le_mul_of_nonneg_right (hk i hi) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = K * ∑ A ∈ R, (visits I D A : ℚ)*f A := by rw [← mul_sum,heq]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      unfold gated
      rw [mul_sum]
      refine sum_le_sum fun A hA => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc A hA) (sq_nonneg _)

def hist (N j : ℕ) (a : ℕ → ℚ) (A : Pattern) : ℚ :=
  ∑ p ∈ activeRows N j, if lab N p = A then a p else 0

theorem compare (R : Finset Pattern) (F : ℚ) (hw : allowed N w)
    {a : ℕ → ℚ} (ha : ∀ p ∈ activeRows N j, a p ≤ 1) :
    gated R (hist N j a) F w ≤ energy N (activeRows N j) w := by
  classical
  let S := R.filter (fun A => F ≤ hist N j a A)
  let f := fun A => (readout w A)^2
  have he : gated R (hist N j a) F w = ∑ A ∈ S, hist N j a A * f A := by
    simp only [gated,S,sum_filter,f,ite_mul,zero_mul]
  rw [he]
  simp only [hist,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  change _ ≤ (residual N w p)^2
  rw [raw_value hp hw]
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq]
  split
  · simpa [f] using mul_le_mul_of_nonneg_right (ha p hp) (sq_nonneg (readout w (lab N p)))
  · exact sq_nonneg _

end Xinghan.CycleLoad
