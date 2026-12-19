import RedMask

namespace Xinghan.Red
open Finset Spectrum

/-- Local packets survive adversarial erasure. Each lost row is billed the
same amount C, irrespective of the magnitude of its original residual. -/
theorem robust {ι : Type*} (I : Finset ι) (R D : Finset ℕ) (F : ι → Finset ℕ)
    (m : ι → ℚ) (C H : ℚ) (r : ℕ → ℚ)
    (hR : ∀ i ∈ I, F i ⊆ R) (hm : ∀ i ∈ I, 0 ≤ m i)
    (hl : ∀ p ∈ R, ∑ i ∈ I.filter (fun i => p ∈ F i), m i ≤ H)
    (h : ∀ i ∈ I, C ≤ ∑ p ∈ F i, (r p)^2) (hc : 0 ≤ C) :
    C * (∑ i ∈ I, m i) ≤ H * ((∑ p ∈ R \ D, (r p)^2) + (R ∩ D).card * C) := by
  let b := fun p => if p ∈ D then C else (r p)^2
  have hb (p) : 0 ≤ b p := by unfold b; split <;> first | exact hc | exact sq_nonneg _
  have hv (i) (hi : i ∈ I) : C ≤ ∑ p ∈ F i, b p := by
    by_cases g : ∃ p ∈ F i, p ∈ D
    · obtain ⟨p,hp,hd⟩ := g
      simpa [b,hd] using (single_le_sum (f:=b) (fun p _ => hb p) hp)
    · push Not at g
      exact (h i hi).trans_eq (sum_congr rfl (fun p hp => by simp [b,g p hp]))
  have hsum : (∑ p ∈ R, b p) = (∑ p ∈ R \ D, (r p)^2) + (R ∩ D).card * C := by
    have hd : R \ D = R.filter fun p => p ∉ D := by ext p; simp
    rw [← nsmul_eq_mul,← sum_const,hd,← filter_mem_eq_inter,sum_filter,sum_filter,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases hx : p ∈ D <;> simp [b,hx]
  rw [← hsum]
  calc
    _ ≤ ∑ i ∈ I, m i * ∑ p ∈ F i, b p := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (hv i hi) (hm i hi)
    _ = ∑ i ∈ I, ∑ p ∈ R, if p ∈ F i then m i * b p else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hR i hi)]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter,← sum_mul]
      exact mul_le_mul_of_nonneg_right (hl p hp) (hb _)

theorem erase_count (R : Finset ℕ) (a : ℕ → ℤ) :
    ((R.filter fun p => a p ≠ 0).card : ℚ) ≤ ∑ p ∈ R, (a p : ℚ)^2 := by
  rw [← mul_one ((_ : ℕ) : ℚ),← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_le_sum fun p _ => ?_
  split
  · rename_i h
    have hp : (1:ℤ) ≤ (a p)^2 := by
      have := sq_pos_of_ne_zero h
      omega
    exact_mod_cast hp
  · exact sq_nonneg _

theorem erased {N j : ℕ} (B : Blocks) (hn : 0 < N) (hp : B.pool ⊆ primePool N)
    (u : ℕ → ℕ) (hu : ∀ i ∈ B.idx, 1 ≤ u i ∧ ∀ q ∈ B.band i, q ≤ u i)
    (hc : (∏ i ∈ B.idx, (u i)^(B.cap i))^2 ≤ N) :
    ∃ w, allowed N w ∧ ∃ D ⊆ windows N j,
      (D.card : ℚ) ≤ energy N (windows N j) w ∧
      energy N (windows N j \ D) w = 0 ∧
      ∀ p ∈ D, ¬ B.quiet (small N (N-p) ∩ B.pool) := by
  obtain ⟨w,hw,he⟩ := B.realize hn hp u hu hc
  let a := fun p => B.alt (small N (N-p) ∩ B.pool)
  have h (p : ℕ) (hp : p ∈ windows N j) : (∑ d ∈ (N-p).divisors, w d) = (a p : ℚ) :=
    he _ (Nat.sub_ne_zero_of_lt (mem_range.mp (mem_filter.mp hp).1))
  refine ⟨w,hw,(windows N j).filter (fun p => a p ≠ 0),filter_subset _ _,?_,?_,?_⟩
  · exact (erase_count _ a).trans_eq (sum_congr rfl fun p hp => by rw [h p hp])
  · apply sum_eq_zero
    intro p hp
    obtain ⟨hr,hq⟩ := mem_sdiff.mp hp
    have g : a p = 0 := by simpa [hr] using hq
    rw [h p hr,g,Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  · intro p hp hq
    exact (mem_filter.mp hp).2 (B.cancel hq)

end Xinghan.Red
