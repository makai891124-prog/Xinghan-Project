import Charges
namespace Xinghan.Halving
open Finset
set_option maxHeartbeats 1000000

def profile (b : ℕ → ℚ) (k j : ℕ) := b (max j (k-j))

theorem equal_mass (b : ℕ → ℚ) (hb : ∀ i, b ((i+1)/2) = 2*b (i+1)) (k : ℕ) :
    ∑ j ∈ range (k+1), profile b k j = b 0 := by
  induction k with
  | zero => simp [profile]
  | succ k ih =>
    let F (i : ℕ) := b (max (k+1-i) ((k+1)/2))
    have step : (∑ j ∈ range (k+1), profile b k j) -
        (∑ j ∈ range (k+1), profile b (k+1) j) = F (k+1) - F 0 := by
      rw [← sum_range_sub F (k+1), ← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simp only [profile,F]
      by_cases h : j ≤ k-j
      · rw [show max j (k-j) = max (k+1-(j+1)) ((k+1)/2) by omega,
            show max j (k+1-j) = max (k+1-j) ((k+1)/2) by omega]
      · rw [show max j (k-j) = max j (k+1-j) by omega,
            show max (k+1-(j+1)) ((k+1)/2) = max (k+1-j) ((k+1)/2) by omega,
            sub_self,sub_self]
    have hlast : profile b (k+1) (k+1) = b (k+1) := by simp [profile]
    have h0 : F 0 = b (k+1) := by unfold F; congr 1; omega
    have h1 : F (k+1) = 2*b (k+1) := by simpa [F] using hb k
    rw [sum_range_succ, hlast]
    linarith

theorem dyadic_loss (b : ℕ → ℚ) (hb : ∀ i, b ((i+1)/2) = 2*b (i+1))
    (h : Antitone b) (k : ℕ) :
    2*b (k+1) + (∑ j ∈ range (k+1),
      (|profile b k j - profile b (k+1) j| +
       |profile b k j - profile b (k+1) (j+1)|)) = 4*b (k+1) := by
  have hx := Charges.edge_loss (k+1) (profile b (k+1)) (profile b k)
    ((equal_mass b hb _).trans (equal_mass b hb _).symm)
    (by intro i hi; apply h; omega) (by intro i hi; apply h; omega)
  have h1 : profile b (k+1) 0 = b (k+1) := by simp [profile]
  have h2 : profile b (k+1) (k+1) = b (k+1) := by simp [profile]
  rw [h1,h2] at hx
  linarith

theorem payment {M m b K L : ℚ} (hp : 0 < M) (hm : 12*m ≤ M)
    (h : 12*m+250+12*b ≤ M) (hk : K ≤ 6*M*b+40*m)
    (hl : L ≤ (121+6*m)*M+K) : 2*L ≤ M^2 := by
  nlinarith only [hp,hm,hk,hl,mul_le_mul_of_nonneg_right h hp.le]

end Xinghan.Halving
