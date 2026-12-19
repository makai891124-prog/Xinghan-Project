import SignLock

namespace Xinghan.Lock
open Finset Twelve

variable {I : Finset ℕ} {N : ℕ}

theorem columns (hn : 0 < N) (sub : I ⊆ activeRows N 3) (f : ℕ → ℚ) :
    (∀ w, allowed N w → ∑ p ∈ I, f p * (residual N w p - 1) = 0) ↔
    (∀ d, d ≠ 1 → priced N d → ∑ p ∈ I.filter (fun p => d ∣ N-p), f p = 0) := by
  let z := fun p => if p ∈ I then f p else 0
  have a : (∀ w, allowed N w → ∑ p ∈ I, f p * (residual N w p - 1) = 0) ↔
      admissibleDual N 3 z := by
    unfold admissibleDual
    apply forall_congr'
    intro w
    apply forall_congr'
    intro hw
    rw [← sum_subset sub (fun p _ ho => by simp [z,ho])]
    exact iff_of_eq (congrArg (fun x : ℚ => x = 0) (sum_congr rfl (fun p hp => by simp [z,hp,residual])))
  rw [a,dualColumns _ _ hn]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro ne
  apply forall_congr'
  intro hd
  rw [← sum_subset sub (fun p _ ho => by simp [z,ho]),sum_filter]
  exact iff_of_eq (congrArg (fun x : ℚ => x = 0) (sum_congr rfl (fun p hp => by simp [z,hp])))

theorem tight (hn : 0 < N) (sub : I ⊆ activeRows N 3) (size : I.card ≤ 11)
    (force : Forces N I) (w : ℕ →₀ ℚ) (hw : allowed N w)
    (low : ∀ p ∈ I, (7*residual N w p)^2 = 9 ∨ (7*residual N w p)^2 ≤ 1) :
    False := by
  obtain ⟨u,hu,orth⟩ := Eight.optimal_rows hn sub
  let f := fun p => 7*residual N w p
  let z := fun p => 7*residual N u p
  have e : 98 ≤ ∑ p ∈ I, z p ^ 2 := by
    have a := force _ hu
    change 2 ≤ ∑ p ∈ I, (residual N u p)^2 at a
    simp only [z,mul_pow,← mul_sum]
    linarith
  have t : (∑ p ∈ I, z p ^ 2) = 7 * ∑ p ∈ I, z p := by
    have a := orth u hu
    simp only [mul_sub,mul_one,← sq,sum_sub_distrib] at a
    simp only [z,mul_pow,← mul_sum]
    linarith
  have g : ∑ p ∈ I, z p * f p = 7 * ∑ p ∈ I, z p := by
    have a := orth w hw
    simp only [mul_sub,mul_one,sum_sub_distrib] at a
    simp only [f,z,mul_mul_mul_comm (7:ℚ) _ 7,← mul_sum]
    linarith
  have d : ∑ p ∈ I, (f p - z p)^2 = (∑ p ∈ I, (f p)^2) - ∑ p ∈ I, z p ^ 2 := by
    have h (p : ℕ) : (f p - z p)^2 = (f p)^2 + z p ^ 2 - 2*(z p * f p) := by ring
    simp_rw [h]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
    linarith
  have b : 98 ≤ ∑ p ∈ I, (f p)^2 := by
    have l := sum_nonneg (s:=I) (fun p _ => sq_nonneg (f p - z p))
    linarith
  have m (p : ℕ) (hp : p ∈ I) : (f p)^2 ≤ 9 := by
    rcases low p hp with h|h
    · exact h.le
    exact h.trans (by norm_num)
  have nc := sum_le_sum m
  rw [sum_const,nsmul_eq_mul] at nc
  have card : I.card = 11 := by
    by_contra ne
    have a : (I.card:ℚ) ≤ 10 := by exact_mod_cast (show I.card ≤ 10 by omega)
    linarith
  rw [card] at nc
  norm_num only [Nat.cast_ofNat] at nc
  have k (p : ℕ) (hp : p ∈ I) : (f p)^2 = 9 := by
    rcases low p hp with h|h
    · exact h
    have q := sum_le_sum (s := I.erase p) (fun i hi => m i (mem_erase.mp hi).2)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hp,card] at q
    norm_num at q
    rw [← add_sum_erase _ _ hp] at b
    change (f p)^2 ≤ 1 at h
    linarith
  have sign (p : ℕ) (hp : p ∈ I) : f p = -3 ∨ f p = 3 := by
    exact or_comm.mp (sq_eq_sq_iff_eq_or_eq_neg.mp (show (f p)^2 = (3:ℚ)^2 by rw [k p hp]; norm_num))
  have h1 : ∑ p ∈ I, (f p-z p)^2 ≤ 1 := by linarith
  have mass : 14 ≤ ∑ p ∈ I, z p := by linarith
  have flip : ∀ d, d ≠ 1 → priced N d → ∑ p ∈ I.filter (fun p => d ∣ N-p), f p = 0 := by
    intro d hd hh
    apply lock card sign mass h1 _ (filter_subset _ _)
    rw [show z = fun p => 7*residual N u p by rfl,← mul_sum,(columns hn sub _).mp orth d hd hh,mul_zero]
  have ff := (columns hn sub f).mpr flip w hw
  have ft : ∑ p ∈ I, (f p)^2 = 7*∑ p ∈ I, f p := by
    simp only [f,mul_sub,mul_one,sum_sub_distrib,mul_assoc,← sq,← mul_sum] at ff
    simp only [f,mul_pow,← mul_sum]
    linarith
  rw [sum_congr rfl k,sum_const,nsmul_eq_mul,sums I sign,card] at ft
  norm_num only [Nat.cast_ofNat] at ft
  let r := (I.filter (fun p => f p = -3)).card
  have aa : (r:ℚ) < 4 := by dsimp [r];linarith
  have bb : 3 < (r:ℚ) := by dsimp [r];linarith
  have au : r < 4 := by exact_mod_cast aa
  have bu : 3 < r := by exact_mod_cast bb
  omega

end Xinghan.Lock
