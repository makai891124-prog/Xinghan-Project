import Conjectures.Goldbach.Hpz52aCompress

namespace Xinghan.PriceRank
open Finset
noncomputable section

def evalRows (S : Finset ℕ) (a : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (j : ℕ) :=
    ∑ i ∈ S, a i * M i j

theorem active_rank (S J : Finset ℕ) (a c : ℕ → ℝ) (M : ℕ → ℕ → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (L : (ℕ → ℝ) → ℝ)
    (price : ℕ → ℝ) (cap cost : ℝ)
    (lower : ∀ T ⊆ S, ∀ b : ℕ → ℝ, (∀ i ∈ T, 0 < a i * b i) →
       (∑ i ∈ T, c i * |b i|) ≤ ∑ i ∈ S, c i * |a i| →
       (∑ i ∈ T, price i) < cost → cap ≤ L (evalRows T b M))
    (reads : ∀ T ⊆ S, ∀ b : ℕ → ℝ, (∀ j ∈ J, evalRows T b M j = evalRows S a M j) →
       L (evalRows T b M) = L (evalRows S a M))
    (low : L (evalRows S a M) < cap) :
    ∃ T ⊆ S, T.card ≤ J.card ∧ cost ≤ ∑ i ∈ T, price i := by
  obtain ⟨T,ht,hj,b,hs,hb,hc'⟩ := Conjectures.Goldbach.Hpz52aCompress S J a c M hc
  refine ⟨T,ht,hj,le_of_not_gt ?_⟩
  intro h
  have h' := lower T ht b hs hc' h
  rw [reads T ht b hb] at h'
  exact not_lt.mpr h' low

theorem rank_bound {S T J : Finset ℕ} {c : ℕ → ℝ} {t p : ℝ}
    (hs : T ⊆ S) (hj : T.card ≤ J.card) (hp : 0 ≤ p)
    (hu : ∀ i ∈ S, c i ≤ p) (hc : t ≤ ∑ i ∈ T, c i) :
    t ≤ J.card * p := by
  have h := sum_le_sum (s := T) (f := c) (g := fun _ => p) fun i hi => hu i (hs hi)
  rw [sum_const,nsmul_eq_mul] at h
  exact (hc.trans h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp)

theorem approximate {x y e t : ℝ} (h : |x-y| ≤ e) (b : t ≤ |y|) : t ≤ |x| + e := by
  have := abs_add_le x (y-x)
  rw [abs_sub_comm y x,show x+(y-x)=y by ring] at this
  linarith

theorem span_cost (S : Finset ℕ) (c : ℕ → ℝ) (E : Finset ℕ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (p : ℕ → ℝ) (B t : ℝ)
    (M : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ)
    (lower : ∀ T ⊆ S, ∀ b : ℕ → ℝ, (∑ i ∈ T, p i) < t → B ≤ F (evalRows T b M))
    (read : ∀ T ⊆ S, ∀ b : ℕ → ℝ, (∀ j ∈ E, evalRows T b M j = evalRows S a M j) →
       F (evalRows T b M) = F (evalRows S a M))
    (low : F (evalRows S a M) < B) :
    ∃ T ⊆ S, T.card ≤ E.card ∧ t ≤ ∑ i ∈ T, p i :=
  active_rank S E a c M hc F p B t (fun T ht b _ _ => lower T ht b) read low

end
end Xinghan.PriceRank
