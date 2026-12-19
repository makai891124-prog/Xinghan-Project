import StarFour
namespace Xinghan.StarFour
open Finset Parity

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem separated : ∀ i l, row i = row l → i = l := by decide +kernel

def unit (i : Fin 11) : ℤ := (sign i).sign

theorem per_unit : ∀ i, |unit i| = 1 ∧ (unit i)^2 = 1 ∧ |sign i| * unit i = sign i := by
  decide +kernel

def samples (N j : ℕ) (x : Fin 4 → ℕ) (i : Fin 11) :=
    (activeRows N j).filter (fun p => lab N p = (row i).image x)

def enough (N j : ℕ) (x : Fin 4 → ℕ) : Prop :=
    ∀ i, 8*|sign i| ≤ ((samples N j x i).card:ℤ)

variable {N j : ℕ} {x : Fin 4 → ℕ}

/-- Each batch is paid at unit strength. Distinct batches have distinct labels.
The eleven inequalities suffice without capturing all available prime rows. -/
theorem cap (hf : fits N x) (hs : enough N j x) :
    capOK N j 1 := by
  have ex (i : Fin 11) : ∃ R ⊆ samples N j x i, (R.card:ℤ) = 8*|sign i| := by
    obtain ⟨R,hR,hc⟩ := exists_subset_card_eq (Int.toNat_le.mpr (hs i))
    exact ⟨R,hR,by rw [hc,Int.toNat_of_nonneg (by positivity)]⟩
  choose R hR hc using ex
  have hbatch {p : ℕ} {i : Fin 11} (hp : p ∈ R i) :
      p ∈ activeRows N j ∧ lab N p = (row i).image x := mem_filter.mp (hR i hp)
  have one {p : ℕ} {i k : Fin 11} (hi : p ∈ R i) (hk : p ∈ R k) : i = k := by
    have h := (hbatch hi).2.symm.trans (hbatch hk).2
    apply separated
    exact Subset.antisymm ((image_subset_image_iff hf.1).mp h.le)
      ((image_subset_image_iff hf.1).mp h.ge)
  let a := fun p => ∑ i, if p ∈ R i then unit i else 0
  have hit {p : ℕ} {i : Fin 11} (hi : p ∈ R i) : a p = unit i := by
    unfold a
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
    exact fun k _ h => ite_eq_right fun hk => h (one hk hi)
  have tally (f : ℕ → ℤ → ℤ) (hf0 : ∀ p, f p 0 = 0) :
      (∑ p ∈ activeRows N j, f p (a p)) = ∑ i, ∑ p ∈ R i, f p (unit i) := by
    calc
      _ = ∑ p ∈ activeRows N j, ∑ i, if p ∈ R i then f p (unit i) else 0 := by
        refine sum_congr rfl fun p _ => ?_
        by_cases h : ∃ i, p ∈ R i
        · obtain ⟨i,hi⟩ := h
          rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi,hit hi]
          exact fun k _ h => ite_eq_right fun hk => h (one hk hi)
        · push Not at h
          simp [a,h,hf0]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter,show (activeRows N j).filter (fun p => p ∈ R i) = R i by
          ext p; exact mem_filter.trans ⟨And.right,fun hp => ⟨(hbatch hp).1,hp⟩⟩]
  have tall (B : Pattern) :
      (∑ p ∈ (activeRows N j).filter (fun p => B ⊆ lab N p), a p) =
      8*∑ i, if B ⊆ (row i).image x then sign i else 0 := by
    rw [sum_filter,tally (fun p z => if B ⊆ lab N p then z else 0) (fun _ => by simp),
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl (show ∀ p ∈ R i, (if B ⊆ lab N p then unit i else 0) =
      if B ⊆ (row i).image x then unit i else 0 from fun p hp => by rw [(hbatch hp).2]),
      sum_const,nsmul_eq_mul,hc]
    split <;> simp [mul_assoc,(per_unit i).2.2]
  have hm : ∑ p ∈ activeRows N j, a p = 16 := by
    simpa [total] using tall ∅
  have hq : ∑ p ∈ activeRows N j, (a p)^2 = 128 := by
    rw [tally (fun _ z => z^2) (by simp)]
    simp only [fun i => (per_unit i).2.1,sum_const,nsmul_eq_mul,hc,mul_one,← mul_sum,expense]
    norm_num
  refine ⟨a,fun p _ => ?_,fun B hb => ?_,?_,?_⟩
  · by_cases h : ∃ i, p ∈ R i
    · obtain ⟨i,hi⟩ := h
      simp [hit hi,(per_unit i).1]
    · push Not at h
      simp [a,h]
  · rw [tall,cancel hf hb,mul_zero]
  · rw [hq]
    norm_num
  · rw [hm,hq]
    norm_num

theorem refutation (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      ∃ x, fits (2*m) x ∧ enough (2*m) j x) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := g j hj K
  obtain ⟨x,hx,he⟩ := hs m hm hk hn h4 hsize hg hf
  apply (obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr (cap_energy (by omega) (cap hx he))

end Xinghan.StarFour

