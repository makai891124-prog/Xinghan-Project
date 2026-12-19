import ClipAdjoint

namespace Xinghan.MaskCost
open Finset Xinghan.PriceRepair

variable {α : Type*} [DecidableEq α]
noncomputable section
set_option maxHeartbeats 900000

theorem subprice (w a : Finset α → ℝ) (ok : Finset α → Prop)
    [DecidablePred (safe ok)] (h : ∀ t, ok t → a t = val w t)
    (s : Finset α) :
    |val (cut w ok) s| ≤ (2:ℝ)^s.card * ∑ t ∈ s.powerset, |a t| := by
  have he (d : Finset α) (hd : d ∈ s.powerset) :
      |cut w ok d| ≤ ∑ t ∈ s.powerset, |a t| := by
    by_cases d0 : safe ok d
    · simp only [cut,d0,↓reduceIte]
      have hw := congrArg (fun x : ℝ => |x|) (difference w d)
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hw
      rw [← hw]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (powerset_mono.mpr (mem_powerset.mp hd)) (fun _ _ _ => abs_nonneg (a _)))
      refine sum_le_sum fun t ht => ?_
      rw [h t (d0 t (mem_powerset.mp ht))]
      simp [abs_mul]
    simp only [cut,d0,↓reduceIte,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  unfold PriceRepair.val
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hv := sum_le_sum he
  simpa only [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hv

theorem defect (w a : Finset α → ℝ) (ok : Finset α → Prop)
    [DecidablePred (safe ok)] (h : ∀ t, ok t → a t = val w t)
    (s : Finset α) :
    |val (cut w ok) s - a s| ≤
      if safe ok s then 0 else 2 * (2:ℝ)^s.card * ∑ t ∈ s.powerset, |a t| := by
  split_ifs with hs
  · rw [reads hs,h s (hs s (Subset.refl _))]
    simp
  have h1 := single_le_sum (s := s.powerset) (f := fun i => |a i|)
    (fun _ _ => abs_nonneg _) (mem_powerset.mpr (Subset.refl s))
  have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := s.card))
    (sum_nonneg (s := s.powerset) (f := fun i => |a i|) (fun _ _ => abs_nonneg _))
  linarith only [abs_sub (val (cut w ok) s) (a s), subprice w a ok h s,h1,h2]

omit [DecidableEq α] in
theorem weighted_loss (U : Finset (Finset α)) (p a : Finset α → ℝ)
    (hp : ∀ s ∈ U, 0 ≤ p s) :
    (∑ s ∈ U, p s * ((4:ℝ)^s.card * ∑ t ∈ s.powerset, |a t|))^2 ≤
      (∑ s ∈ U, p s * (32:ℝ)^s.card) *
      ∑ s ∈ U, p s * ∑ t ∈ s.powerset, (a t)^2 := by
  let W := U.sigma (fun s => s.powerset)
  have h := RecoveryBound.weighted W (fun x => p x.1)
    (fun x => (4:ℝ)^x.1.card) (fun x => |a x.2|) (fun x hx => hp _ (mem_sigma.mp hx).1)
  unfold W at h
  rw [sum_sigma,sum_sigma,sum_sigma] at h
  simp_rw [← mul_sum,sq_abs] at h
  have coeff (s : Finset α) :
      (∑ _t ∈ s.powerset, ((4:ℝ)^s.card)^2) = (32:ℝ)^s.card := by
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_mul,mul_comm s.card,pow_mul,← mul_pow]
    norm_num
  simp_rw [coeff] at h
  exact h

theorem joint_loss (U : Finset (Finset α)) (p a : Finset α → ℝ)
    {C : ℝ} (budget : ∀ t ∈ U, ∑ s ∈ U, (if t ⊆ s then p s else 0) ≤ C * p t)
    (down : ∀ s ∈ U, s.powerset ⊆ U) :
    (∑ s ∈ U, p s * ∑ t ∈ s.powerset, (a t)^2) ≤
    C * ∑ t ∈ U, p t * (a t)^2 := by
  have e (s : Finset α) (hs : s ∈ U) :
      p s * ∑ t ∈ s.powerset, (a t)^2 =
        ∑ t ∈ U, (if t ⊆ s then p s else 0) * (a t)^2 := by
    have k : U.filter (· ⊆ s) = s.powerset := by
      ext t
      simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp (fun ht => down _ hs (mem_powerset.mpr ht))
    rw [← k,sum_filter,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl e,sum_comm,mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (budget t ht) (sq_nonneg _)

end
end Xinghan.MaskCost
