import Mathlib

namespace Xinghan.PriceBand
open Finset
set_option maxHeartbeats 1500000

variable {α ι : Type*}

theorem positive_blend (x y u c : ℝ) (hx : x ≤ c) (hy : y ≤ c)
    (hu : 0 ≤ u) (hv : u ≤ 1) : (1-u)*x+u*y ≤ c := by
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hv),mul_le_mul_of_nonneg_left hy hu]

def blend (u : ℝ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => a i
  | n+1, i => (1-u)*blend u a n i + u*blend u a n (i+1)

theorem bounded (u : ℝ) (a : ℕ → ℝ) (c : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
    (n i : ℕ) (h : ∀ j, i ≤ j → j ≤ i+n → a j ≤ c) :
    blend u a n i ≤ c := by
  induction n generalizing i with
  | zero => exact h i le_rfl (by omega)
  | succ n ih =>
    rw [blend]
    exact positive_blend _ _ _ _ (ih i (fun j hj he => h _ hj (by omega)))
      (ih (i+1) (fun j hj he => h _ (by omega) (by omega))) hu hv

theorem split_left (u : ℝ) (a : ℕ → ℝ) (n i : ℕ) :
    blend (u/2) a n i = blend u (fun k => blend (1/2) a k i) n 0 := by
  have aux : ∀ (b : ℕ → ℝ) (m j : ℕ), blend u b m (j+1) =
      blend u (fun k => b (k+1)) m j := by
    intro b m j
    induction m generalizing j with
    | zero => rfl
    | succ m ih => simp only [blend, ih]
  have lin : ∀ (b c : ℕ → ℝ) (m j : ℕ),
      blend u (fun k => (1-1/2)*b k+1/2*c k) m j =
      (1-1/2)*blend u b m j+1/2*blend u c m j := by
    intro b c m j
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [blend,ih,ih,blend,blend]
      ring
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [blend,blend,aux _ n 0]
    simp only [blend]
    rw [lin (fun k => blend (1/2) a k i) (fun k => blend (1/2) a k (i+1)),ih,ih]
    ring

theorem discharge (P : ℝ) (S : Finset ι) (W : ι → ℝ) (e : ℝ)
    (hs : S.Nonempty) (hn : S.card ≤ 5) (he : 0 ≤ e)
    (h1 : ∀ i ∈ S, P ≤ W i + e) (h5 : ∀ i ∈ S, P/5 ≤ W i + e) :
    P - (∑ i ∈ S, W i) ≤ 5*e := by
  have a : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hs
  have b : (S.card : ℝ) ≤ 5 := by exact_mod_cast hn
  by_cases hp : 0 ≤ P
  · have h := sum_le_sum h1
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at h
    nlinarith
  · have h := sum_le_sum h5
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at h
    nlinarith

theorem transfer [DecidableEq ι] (A : Finset α) (q : α → Finset ι) (W : α → ι → ℝ)
    (P T : α → ℝ) (e t K : ℝ)
    (he : 0 ≤ e) (_hk : 0 ≤ K) (hc : ∀ a ∈ A, P a ≤ K)
    (hn : ∀ a ∈ A, (q a).card ≤ 5)
    (h0 : ∀ a ∈ A, q a = ∅ → t ≤ T a → P a ≤ e)
    (h1 : ∀ a ∈ A, ∀ i ∈ q a, P a ≤ W a i + e)
    (h5 : ∀ a ∈ A, ∀ i ∈ q a, P a/5 ≤ W a i + e) :
    (∑ a ∈ A, (P a - ∑ i ∈ q a, W a i)) ≤
    (A.card:ℝ)*(5*e) + ((A.filter fun a => q a = ∅ ∧ T a < t).card:ℝ)*K := by
  classical
  have step : ∀ a ∈ A, P a - (∑ i ∈ q a, W a i) ≤
      5*e + if q a = ∅ ∧ T a < t then K else 0 := by
    intro a ha
    by_cases g : q a = ∅
    · rw [g,sum_empty,sub_zero]
      by_cases y : T a < t
      · rw [ite_eq_left ⟨rfl,y⟩]
        linarith [hc a ha]
      · rw [ite_eq_right (by simp [y])]
        linarith [h0 a ha g (le_of_not_gt y)]
    · rw [ite_eq_right (by simp [g]),add_zero]
      exact discharge _ _ _ _ (nonempty_iff_ne_empty.mpr g) (hn a ha) he (h1 a ha) (h5 a ha)
  have h := sum_le_sum step
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  exact h

theorem numeric : (1627593348:ℝ)/10^12 - 5*(1/24000) > 14/10000 := by norm_num

end Xinghan.PriceBand