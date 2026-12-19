import SelectedResidual
import TwelveCut

namespace Xinghan.Lock
open Finset
variable {I : Finset ℕ} {z f : ℕ → ℚ}

theorem sums (J : Finset ℕ) (s : ∀ i ∈ J, f i = -3 ∨ f i = 3) :
    ∑ i ∈ J, f i = 3*(J.card:ℚ)-6*((J.filter (fun i => f i = -3)).card:ℚ) := by
  have t (i : ℕ) (hi : i ∈ J) : f i = 3 - if f i = -3 then 6 else 0 := by
    rcases s i hi with e|e <;> norm_num [e]
  rw [sum_congr rfl t,sum_sub_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  ring

theorem difference (h : ∑ i ∈ I, (f i-z i)^2 ≤ 1)
    (J : Finset ℕ) (sub : J ⊆ I) :
    (∑ i ∈ J, f i - ∑ i ∈ J, z i)^2 ≤ (J.card:ℚ) := by
  have b := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℚ)) (fun i => f i-z i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_sub_distrib] at b
  have u : ∑ i ∈ J, (f i-z i)^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans h
  exact b.trans (mul_le_of_le_one_right (by positivity) u)

theorem lock (size : I.card = 11) (s : ∀ i ∈ I, f i = -3 ∨ f i = 3)
    (high : 14 ≤ ∑ i ∈ I, z i)
    (h : ∑ i ∈ I, (f i-z i)^2 ≤ 1)
    (J : Finset ℕ) (sub : J ⊆ I) (hj : ∑ i ∈ J, z i = 0) :
    ∑ i ∈ J, f i = 0 := by
  have a := difference h I (Subset.refl _)
  rw [sums I s,size] at a
  norm_num only [Nat.cast_ofNat] at a
  have b : (I.filter (fun i => f i = -3)).card ≤ 3 := by
    by_contra! hb
    have v : 4 ≤ ((I.filter (fun i => f i = -3)).card:ℚ) := by exact_mod_cast hb
    nlinarith
  have c := difference h J sub
  have e := sums J (fun i hi => s i (sub hi))
  rw [e,hj,sub_zero] at c
  have m := (card_le_card sub).trans size.le
  have k := (card_le_card (filter_subset_filter (fun i => f i = -3) sub)).trans b
  have t : (J.card:ℚ) ≤ 11 := by exact_mod_cast m
  let n := (J.filter (fun i => f i = -3)).card
  have e1 : J.card ≤ 2*n+1 := by
    by_contra! hg
    have g : 2*(n:ℚ)+2 ≤ (J.card:ℚ) := by exact_mod_cast (show 2*n+2 ≤ J.card by omega)
    unfold n at g
    nlinarith
  have e2 : 2*n ≤ J.card+1 := by
    by_contra! hg
    have g : (J.card:ℚ)+2 ≤ 2*(n:ℚ) := by exact_mod_cast (show J.card+2 ≤ 2*n by omega)
    unfold n at g
    nlinarith
  have j7 : (J.card:ℚ) ≤ 7 := by exact_mod_cast (show J.card ≤ 7 by unfold n at e1; omega)
  have en : J.card = 2*n := by
    rcases lt_trichotomy J.card (2*n) with a|a|a
    · have g : (J.card:ℚ)+1 ≤ 2*(n:ℚ) := by exact_mod_cast (show J.card+1 ≤ 2*n by omega)
      unfold n at g
      nlinarith
    · exact a
    · have g : 2*(n:ℚ)+1 ≤ (J.card:ℚ) := by exact_mod_cast (show 2*n+1 ≤ J.card by omega)
      unfold n at g
      nlinarith
  rw [e,en]
  unfold n
  push_cast
  ring

theorem half_odd (J : Finset ℕ) (s : ∀ i ∈ J, f i = -1/2 ∨ f i = 1/2)
    (sz : J.card = 7) : ∑ i ∈ J, f i ≠ 2 := by
  intro h
  have e := sums (f:=fun i => 6*f i) J (by
    intro i hi
    rcases s i hi with e|e <;> norm_num [e])
  rw [← mul_sum,h,sz] at e
  norm_num only [Nat.cast_ofNat] at e
  let t := (J.filter (fun i => 6*f i = -3)).card
  have u : (t:ℚ) < 2 := by dsimp [t]; linarith
  have v : 1 < (t:ℚ) := by dsimp [t]; linarith
  have hu : t < 2 := by exact_mod_cast u
  have hv : 1 < t := by exact_mod_cast v
  omega

end Xinghan.Lock
