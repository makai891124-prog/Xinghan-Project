import BandMove
namespace Xinghan.Move
open Finset

variable {t n : ℕ}

/-- A left-decomposed and a right-decomposed contribution, both indexed by the left coordinate. -/
noncomputable def raw (t n : ℕ) (l r : ℕ → ℝ) :=
   ∑ x ∈ band t, l x + ∑ y ∈ mirror t, r (n-y)

theorem pointwise (l r : ℕ → ℝ) {B : ℝ}
    (h : ∀ x ∈ band t, l x + r x ≤ if x.Prime ∧ (n-x).Prime then B else 0) :
    ∑ x ∈ band t, (l x + r x) ≤ (↑(pairs t n).card:ℝ)*B := by
  have e := sum_le_sum h
  rwa [← sum_filter,sum_const,nsmul_eq_mul] at e

theorem aligned (hl : 100*t ≤ n) (hu : n ≤ 101*t)
    (l r : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ x ∈ band t ∪ shifted t n, |r x| ≤ B)
    (h : ∀ x ∈ band t, l x + r x ≤ if x.Prime ∧ (n-x).Prime then B else 0) :
    raw t n l r ≤ ((↑(pairs t n).card:ℝ) + 2*(↑(n-100*t):ℝ))*B := by
  have h1 := pointwise l r h
  rw [sum_add_distrib] at h1
  have h2 := (le_abs_self _).trans (transfer hl hu r hb hr)
  unfold raw
  rw [add_mul]
  linarith only [h1,h2]

theorem gap (hl : 100*t ≤ n) (hu : n ≤ 101*t) (l r : ℕ → ℝ) {B δ M : ℝ} (hb : 0 ≤ B)
    (hr : ∀ x ∈ band t ∪ shifted t n, |r x| ≤ B)
    (h : ∀ x ∈ band t, l x + r x ≤ if x.Prime ∧ (n-x).Prime then B else 0)
    (hmain : 3*δ ≤ M) (htail : 2*(↑(n-100*t):ℝ)*B ≤ δ)
    (hfew : (↑(pairs t n).card:ℝ)*B ≤ δ) :
    raw t n l r - M ≤ -δ := by
  have e := aligned hl hu l r hb hr h
  rw [add_mul] at e
  linarith only [hmain,htail,hfew,e]

theorem small_effective (A : Finset ℕ) (v : ℕ → ℝ) {δ K E : ℝ} {k : ℕ}
    
    (hgap : ∀ n ∈ A, v n ≤ -δ)
    (hbranch : K*E ≤ (A.card:ℝ)^(2*k) → |∑ n ∈ A, v n| < δ*A.card) :
    (A.card:ℝ)^(2*k) < K*E := by
  by_contra! hh
  have h := sum_le_sum hgap
  rw [sum_const,nsmul_eq_mul] at h
  have h' := (abs_lt.mp (hbranch hh)).1
  linarith

theorem frozen_gap {j : ℕ} (hj : 3 ≤ j) (hl : 100*t ≤ n) (hu : n ≤ 101*t)
    (hn : j^3 < n) (h4 : 4 ∣ n) (hc : certificate n j)
    (l r : ℕ → ℝ) {B δ M : ℝ} (hb : 0 ≤ B) (hd : 0 < δ)
    (hr : ∀ x ∈ band t ∪ shifted t n, |r x| ≤ B)
    (h : ∀ x ∈ band t, l x + r x ≤ if x.Prime ∧ (n-x).Prime then B else 0)
    (hmain : 3*δ ≤ M) (htail : 2*(↑(n-100*t):ℝ)*B ≤ δ) :
    raw t n l r - M ≤ -δ := by
  apply gap hl hu l r hb hr h hmain htail
  simp [vacant hj hl hu hn h4 hc,hd.le]

end Xinghan.Move
